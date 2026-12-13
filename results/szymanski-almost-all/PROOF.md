# Almost every request in an arbitrary hypercube permutation

## Statement

Let $`Q_n`$ have the binary words of length $`n`$ as vertices, with both arcs on each edge between words differing in one place. For a permutation $`\pi`$, a request is the ordered pair from $`x`$ to $`\pi(x)`$. A routing of a subset supplies a directed path for each request in the subset, with no arc shared between paths. Opposite directions are separate resources. A fixed point can use the empty path.

**Theorem.** Put $`\gamma=10^{-6}`$. For every $`n`$ and every permutation there is a distribution on routings of subsets such that each request belongs to the routed subset with probability at least $`1-O(n^{-\gamma})`$. The constant is absolute. Paths may be taken to have length at most $`4n/3`$.

Consequently for any nonnegative request weights there is a single routing serving at least a $`1-O(n^{-\gamma})`$ fraction of the total weight. Take expectations and then a realization attaining at least the expectation. Unit weights give $`(1-o(1))2^n`$ simultaneous requests in the worst case. Partial permutations can be completed arbitrarily.

The exponent is a convenient choice for the proof. This asymptotic statement leaves the exact all-requests problem of [Szymanski](https://experts.mcmaster.ca/scholarly-works/135591) open. [Gu and Tamaki](https://doi.org/10.1006/jpdc.1997.1358) give a partition into two separately routable equal halves. We do not require shortest paths.

## 1. Fractional routes

It suffices to consider large $`n`$. We use a random intermediate vertex as in two-phase permutation routing. For each request, sample an independent uniform cube word $`z`$ and take shortest walks from $`x`$ to $`z`$ and from $`z`$ to $`\pi(x)`$, independently ordering the differing bits uniformly on each leg. Keep only outcomes for which both lengths lie in $`[n/3,2n/3]`$. Do not renormalize.

Our resources are the directed arcs and a separate token for each request. A route $`E`$ is a labelled outcome with resource set consisting of its token and the union of its two arc sets. We use the same letter for the resource set, allowing distinct outcomes with the same set. Write $`w_E^0`$ for its sampling probability for its request. Every set has size at most $`2n`$. A disjoint family of sets gives a routing, since repeated vertices in a walk can be removed by erasing closed subwalks.

For resources $`a,b`$ define

```math
\mu_a(E)=w_E^0 \mathbf{1}_{a\in E},
\qquad d_{ab}=\sum_{E\ni a,b}w_E^0\quad(a\ne b),
\qquad d_{aa}=0.
```

Each $`\mu_a`$ has mass at most one. Indeed, before truncation, each leg separately contributes total weight $`1/2`$ at each arc. For the first leg the starting points range over the whole cube, and for the second the destinations do, by bijectivity. The laws summed over requests are arc-transitive and the mean length of each leg is $`n/2`$. Taking unions and truncating can only decrease arc loads. Every token has mass $`1-O(\exp(-c_0 n))`$ by the binomial tail bound for the two lengths, for an absolute $`c_0>0`$. In particular

```math
\sum_b d_{ab}\le 2n.
\tag{1}
```

We record two properties of these measures. All bounds below are uniform in the permutation. For any route $`F`$,

```math
h_F(a):=\sum_{b\in F}d_{ab}=O(1/n).
\tag{2}
```

For any set $`U`$ of at most $`C n^5`$ resources, with fixed $`C`$, and $`0\le\lambda\le1/200`$,

```math
\sum_E\mu_a(E)n^{\lambda|E\cap U|}=O_C(n^{34\lambda}).
\tag{3}
```

In particular $`\sum_{b\in U}d_{ab}=O_C(1)`$ by (3) with $`\lambda=1/200`$ and Jensen's inequality, adding missing mass at zero visits.

### How to expose a leg

For a token, condition on the intermediate word. Each retained leg has fixed endpoints and a uniform permutation of at least $`n/3`$ coordinates. View its first half from the start, and its last half in reverse from the end. The steps in either piece are a sample without replacement, with known starting point and at least $`n/7`$ available choices throughout for large $`n`$. The two pieces need not be independent.

For an arc $`a`$, dominate $`\mu_a`$ by counting separately the two possible legs containing it. Each contribution has mass at most $`1/2`$. For the leg containing $`a`$, ignore truncation of the other leg when bounding a nonnegative function of this leg alone. Given length and position of $`a`$, the other flips are a uniform ordered selection without replacement from the other $`n-1`$ coordinates. Indeed, before conditioning on $`a`$, the initial word of this leg is uniform and independent of the ordered flips given the length. For each list with the prescribed coordinate at the specified position there is exactly one initial word producing the specified arc. Expose backward from its tail and forward from its head, excluding $`a`$ itself. Again each piece has at least $`n/7`$ choices available throughout since the entire length is at most $`2n/3`$. For the other leg, condition on both endpoints of both legs. Its order is still uniform, and it splits as for a token. These marginal descriptions suffice for bounds on sums and for Hölder's inequality under the original subprobability measures.

### Proof of (2)

In any such piece, suppose the initial pool contains $`m`$ possible flips. The probability of any specified directed step at position $`s+1`$ is at most

```math
\frac{1}{\binom ms(m-s)}.
```

The starting vertex of the step fixes the set of the first $`s`$ flips in the direction of exposure. For reverse exposure use reversed arcs. A shortest leg has at most $`2s+1`$ vertices in a ball of radius $`s`$, by the distance between the first and last such vertices. Thus at most $`2(2s+1)`$ arcs of $`F`$ are candidates. Summing gives $`O(1/n)`$ per piece. Indeed $`m-s\ge n/7`$, and beyond $`s=0,1,2`$ the binomial coefficient is at least $`\binom m3`$. When anchoring at a token there is no other token to count. When anchoring at an arc, the mass for the one token of $`F`$ is also $`O(1/n)`$ by the same single-step bound with that token as anchor. The anchored resource itself is excluded by $`d_{aa}=0`$. This proves (2).

### Proof of (3)

In one piece count positions whose arcs lie in $`U`$. Split positions into eight residue classes modulo eight. For each class, count its first position for free. Given the exposure through the preceding position of that class, the next eight flips have at least $`n/7`$ choices available at their start. To hit a specified arc on the eighth flip, the vertex reached after all eight flips is prescribed. It fixes their unordered set. Thus the conditional probability to hit $`U`$ at this position is at most $`C n^5/\binom{\lfloor n/7\rfloor}{8}=O_C(n^{-3})`$. Iterated conditioning shows that for the count $`Z`$ in one class and $`0\le s\le1`$,

```math
{\mathbb E}n^{sZ}\le n^s(1+O_C(n^{-3})n^s)^n=O_C(n^s).
```

There are at most 32 classes over four pieces. Apply Hölder with exponent 32, padding with empty classes. This costs $`O_C(n^{32\lambda})`$. One token and at most one separately anchored arc add at most two visits. This proves (3).

## 2. A continuous random packing

Use the following parameters, with natural logarithms.

```math
T=\gamma\log n,\qquad L=1+n^{-\gamma},
\qquad B_{ab}=n^{1/5}d_{ab}+n^{-3}\quad(a\ne b).
```

The current weight of an available route is $`w_E`$, initially $`w_E^0`$. A removed route has weight zero forever. Define current loads

```math
D_a=\sum_{E\ni a} w_E,\qquad
D_{ab}=\sum_{E\ni a,b}w_E\quad(a\ne b),\qquad D_{aa}=0.
```

Use barriers $`D_a\le L`$ and $`D_{ab}\le B_{ab}`$. When equality is first reached, discard all routes contributing to that load. In a simultaneous tie apply the union of all such discards. These are losses, with no route added to the packing.

There are two kinds of random events $`Y`$, each with a support (also written $`Y`$) and a rate $`r_Y`$.

* A route event has support $`E`$ and rate $`w_E`$. Add that route to the packing.
* A dummy event has singleton support $`\{a\}`$ and rate $`L-D_a`$. Add nothing.

In either case remove all routes meeting the support. Events with the same support are counted separately. The sum of rates meeting any one resource is exactly $`L`$. Write

```math
R(E)=\sum_{Y:Y\cap E\ne\varnothing}r_Y.
```

Between events and barrier discards use the differential equation

```math
\dot w_E=(R(E)-L)w_E.
\tag{4}
```

This defines a finite process up to time $`T`$. The drift is locally Lipschitz and all weights are bounded by the barriers. The sum of rates is bounded by $`L`$ times the number of resources. One may run the deterministic evolution until either a barrier is met or the integrated total rate reaches an independent mean-one exponential variable, choosing an event proportionally to its instantaneous rate in the latter case and restarting. There are finitely many barrier discards, since each removes at least one route. Selected routes are disjoint.

We use the elementary drift rule for this construction. Along the deterministic flow, add to the time derivative of a function the sum of event rates times the corresponding jumps in its value. If the result is nonpositive and barrier discards can only decrease the function, its expected value at a bounded stopping time is at most its initial value. We may also stop just before applying a specified barrier discard. To see this, integrate the ordinary derivative along each flow interval and add the jumps. Conditional on its initial state the next random event of type $`Y`$ has density $`r_Y(t)`$ times the probability that no event has yet occurred, up to the next deterministic stop. Hence the expected sum of random jumps equals the expected integral of the rate-weighted jumps. All functions used here are bounded for each fixed $`n`$ and finite horizon. The same calculation works on stopping at a deterministic flow boundary or after a jump.

### Protecting a fixed route

Fix any labelled route $`F`$ of positive initial weight. Consider the modified law suppressing all random events whose support meets $`F`$. Compute all rates and (4) by the original formulas, including the suppressed rates in $`R`$. Barrier discards still apply. Let $`\tau`$ be the first barrier discard removing $`F`$, or infinity if there is none. Use a subscript $`F`$ on probabilities in this law.

For each $`t`$ the probability density of an original history up to $`t`$ leaving $`F`$ available is the modified history density times

```math
\mathbf{1}_{\tau>t}\exp\left(-\int_0^t R(F)\,ds\right).
```

Indeed on such histories the random event rates for realized events and the deterministic flows agree, and the difference in total event rate is precisely $`R(F)`$. Multiplying by the weight of $`F`$ from (4) cancels this integrated rate. Integrating its selection rate in the original law gives

```math
\Pr(F\text{ selected})
=w_F^0\int_0^T e^{-Lt}\Pr_F(\tau>t)\,dt .
\tag{5}
```

Thus we need to control only barriers on the individual resources and pairs inside $`F`$ under the modified law, uniformly in $`F`$. All remaining estimates refer to this law.

## 3. Individual loads

For any event support or route $`G`$, (2) and the pair barriers give

```math
\sum_{b\in G}D_{ab}\le n^{1/5}h_G(a)+2n^{-2}=O(n^{-4/5}).
\tag{6}
```

For a singleton support the bound follows by including its resource in any initial route containing it, or using zero for a resource in none. Put

```math
J_a=\{b\ne a:n^{1/5}d_{ab}\ge n^{-3}\}.
```

By (1) its size is at most $`2n^{21/5}`$. By (3),

```math
\sum_{b\in J_a} D_{ab}\le 2n^{1/5}\sum_{b\in J_a}d_{ab}=O(n^{1/5}),
\qquad
D_{ab}\le 2n^{-3}\quad(b\notin J_a).
\tag{7}
```

For an event avoiding $`a`$ put $`u(Y)=\sum_{E\ni a,E\cap Y\ne\varnothing} w_E`$. This is the drop in $`D_a`$ at the event, bounded by $`\sum_{b\in Y}D_{ab}`$. By (4), since the total rate through $`a`$ is $`L`$,

```math
\dot D_a=\sum_{Y:a\notin Y}r_Y u(Y).
```

In the modified law we lose part of the compensating downward jumps. The following bounds suffice, with all sums here over events avoiding $`a`$.

```math
\sum_Y r_Y u(Y)^2=O(n^{-3/5}),
\qquad
\sum_{Y:Y\cap F\ne\varnothing}r_Y u(Y)=O(n^{-3/5}).
\tag{8}
```

For the first, use $`u(Y)\le u_1(Y)+u_2(Y)`$, splitting $`\sum_{b\in Y}D_{ab}`$ according to membership in $`J_a`$. We have $`\max u_1=O(n^{-4/5})`$ and $`\sum_Y r_Y u_1(Y)\le L\sum_{b\in J_a}D_{ab}=O(n^{1/5})`$. Also $`\max u_2=O(n^{-2})`$ and $`\sum_Y r_Y u_2(Y)\le L\sum_bD_{ab}=O(n)`$, since the last sum of joint loads is at most $`2nD_a`$. Apply $`(u_1+u_2)^2\le2(u_1^2+u_2^2)`$.

For the second bound the total suppressed rate is at most $`2nL`$, so the contribution of $`u_2`$ is $`O(n^{-1})`$. In $`u_1`$, the terms indexed by $`b\in F`$ contribute at most $`L\sum_{b\in F}D_{ab}=O(n^{-4/5})`$. For $`b\notin F`$ the suppressed rate through $`b`$ is at most $`\sum_{z\in F}D_{bz}=O(n^{-4/5})`$. Now use (7). This proves (8).

Take $`\theta=n^{1/4}`$. Up to a hit on the individual barrier at $`a`$, the drift rule applied to

```math
\exp\left(\theta(D_a-1)-C_1t(\theta+\theta^2)n^{-3/5}\right)
```

gives nonpositive drift for a sufficiently large absolute $`C_1`$. Indeed jumps from events containing $`a`$ can only decrease this function, and for each other unsuppressed event use $`e^{-\theta u}-1\le-\theta u+\theta^2u^2/2`$. The remaining terms are bounded by (8). Stop at the first hit, just before discarding, or at $`T`$. The function starts at most one. Thus

```math
\Pr_F(D_a\text{ reaches }L\text{ by }T)
\le\exp(-n^{1/4-\gamma}+o(1)).
\tag{9}
```

## 4. Pair loads

For routes $`G,H`$, including the possibility of equal routes, define the deterministic bound

```math
A(G,H)=L|G\cap H|+
\sum_{a\in G}\ \sum_{b\in H,\ b\ne a} B_{ab}.
```

At all times this bounds the total rate of events meeting both routes, by a union bound on the two resources hit. A useful point is that $`A`$ is controlled by visits to a set of polynomial size, although there are exponentially many resources. Put

```math
U_G=G\cup\{b:h_G(b)>n^{-3}\}.
```

Since $`\sum_b h_G(b)\le4n^2`$ by (1), this has size $`O(n^5)`$. By (2), for large $`n`$,

```math
A(G,H)\le 3|H\cap U_G|+O(n^{-1}).
\tag{10}
```

Indeed the additive $`n^{-3}`$ terms cost at most $`4/n`$. The terms $`n^{1/5}h_G(b)`$ for $`b\in H`$ are uniformly $`O(n^{-4/5})`$ and at most $`n^{-14/5}`$ off $`U_G`$.

Fix distinct resources $`a,b`$ and put $`p=32`$. For an ordered tuple $`E_1,\ldots,E_p`$, allowing repetitions, let $`E_0=F`$ and put

```math
A_*=\sum_{0\le i\lt j\le p} A(E_i,E_j).
```

Use the function

```math
M(t)=
\sum_{E_1,\ldots,E_p\ \text{each containing }a,b}
\exp((T-t)A_*)\prod_{i=1}^p w_{E_i}.
```

This has nonpositive drift. For one product in the sum, its deterministic relative growth rate from (4) is $`\sum_{i=1}^p R(E_i)-pL`$. An unsuppressed event hitting $`m`$ of these $`p`$ entries removes the product once if $`m\ge1`$. The remaining contribution from this event to relative growth is at most its rate times $`\binom m2`$. A suppressed event also meets $`E_0`$ and contributes at most its rate times $`m`$, covered by pairs with index zero. Thus $`A_*`$ bounds the entire excess, canceled by differentiation of the exponential. Zero products stay zero. Other barrier discards only decrease the sum.

At a hit on the pair barrier, just before its discard, $`M(t)\ge D_{ab}^p=B_{ab}^p`$. The drift rule gives

```math
\Pr_F(D_{ab}\text{ reaches }B_{ab}\text{ by }T)\le M(0)/B_{ab}^p.
\tag{11}
```

### Bounding the initial moment

Use the product measure $`\nu=\mu_a^{\otimes p}`$. The event that every entry also contains $`b`$ has mass $`d_{ab}^p`$. Hölder gives

```math
M(0)\le d_{ab}^{39p/40}
\left(\int e^{40T A_*}\,d\nu\right)^{1/40}.
```

Integrate the entries in reverse order. For each $`j`$, with $`E_0,\ldots,E_{j-1}`$ fixed, the union $`U`$ of their sets from (10) has size $`O(n^5)`$. By (10) and $`120\gamma p\le1/200`$,

```math
\exp\left(40T\sum_{i=0}^{j-1} A(E_i,E_j)\right)
\le O(1)n^{|E_j\cap U|/200}.
```

Its integral against $`\mu_a`$ is $`O(n^{34/200})`$ by (3). The product of these bounds raised to the power $`1/40`$ is $`O(n^{1/5})`$, since $`34p/(200\cdot40)\lt 1/5`$. Consequently (11) is at most

```math
O(n^{1/5})\frac{d_{ab}^{39p/40}}{B_{ab}^p}
\le O\left(n^{1/5-(39p/40)/5+3p/40}\right)
=O(n^{-91/25}).
\tag{12}
```

The inequality uses both $`d_{ab}\le n^{-1/5}B_{ab}`$ and $`B_{ab}\ge n^{-3}`$. In particular no lower estimate on a nonzero initial pair load is needed.

## 5. Conclusion

There are at most $`2n`$ resources and $`2n^2`$ pairs inside the protected route. By (9) and (12),

```math
\Pr_F(\tau\le T)=O(n^{-41/25}).
```

Equation (5) now gives, uniformly in $`F`$,

```math
\Pr(F\text{ selected})
\ge w_F^0(1-O(n^{-41/25}))\frac{1-e^{-LT}}{L}
\ge w_F^0(1-O(n^{-\gamma})).
```

Sum over the possible routes of a given request. These selection events are disjoint by the token, and their initial weights sum to $`1-O(\exp(-c_0 n))`$. This proves the theorem.
