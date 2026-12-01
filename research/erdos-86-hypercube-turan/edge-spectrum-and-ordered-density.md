# Edge spectra and conditional direction densities

Write $a_i(x)$ for the Boolean indicator of the edge in direction $i$ at $x$. It is independent of $x_i$. All Fourier transforms below are on uniform bits in the coordinates other than $i$. The statements concern square-free graphs and their approximations. The full half-density conjecture remains open.

## A two-coordinate influence bound

Let $p$ be the edge density of any model $M$, let $\sigma$ be the fraction of coordinate squares that are full in $M$, and write $x^j$ for $x$ with bit $j$ flipped. Set

```math
D_2=\Pr_{x,i,j,k}\{a_i(x)\ne a_i(x^{j,k})\},
```

where $x$ is uniform and $i,j,k$ are uniformly sampled distinct directions in an $n$-cube with $n\ge3$. Then

```math
(2p-1)_+^2\le \sigma+D_2+\frac{1}{n-1}.
```

To prove this, at a root $x$ and reference direction $k$ put $b_i^k=a_i(x)a_i(x^k)$ for $i\ne k$. If both $b_i^k$ and $b_j^k$ equal one, the square in directions $i,j$ is full unless $a_i(x^j)=0$ or $a_j(x^i)=0$. Under the first exception $a_i(x^k)=1$ and $a_i(x^j)=0$. Its probability is at most $D_2/2$ on average. For fixed directions, interchanging $x^k$ and $x^j$ by the change of root $x\mapsto x^{j,k}$ gives equality of the two probabilities of a one-sided difference. The second exception satisfies the same estimate. Hence $\mathbb E b_i^k b_j^k\le \sigma+D_2$. Let $q=\mathbb E b_i^k$. The union bound gives $q\ge(2p-1)_+$. Conditional on $x,k$, the pair $i,j$ samples without replacement from $n-1$ Boolean values. Jensen's inequality for the square of their mean gives

```math
\mathbb E b_i^k b_j^k\ \ge\ \frac{(n-1)q^2-q}{n-2}.
```

Combining and using $q\le1$ proves the bound.

For a Boolean indicator, the disagreement probability under a two-bit flip is four times the Fourier mass on characters that meet the flipped pair in exactly one coordinate. Averaging gives

```math
D_2=\frac{8}{n}\sum_{i=1}^n\sum_{S\subseteq[n]\setminus\{i\}}
    \frac{|S|(n-1-|S|)}{(n-1)(n-2)}\widehat a_i(S)^2.
```

For example, if the average nonconstant mass is concentrated at degrees $o(n)$ and $n-o(n)$ in the individual indicators, square-free density is at most $1/2+o(1)$. This addresses the individual indicators, while the [degree spectrum near the extremum](extremal-density-spectrum.md) concerns their average.

## Many possible centers for the spectrum

Fix $t\ge1$. For each direction $i$, choose $t$ sets $T_{i,1},\ldots,T_{i,t}$ in the coordinates other than $i$. Their sizes and their choices in each direction may vary arbitrarily with $n$. Define a weighted distance of the edge spectra from those centers by

```math
\Delta=\frac1n\sum_i\sum_S \widehat a_i(S)^2
             \min_{\ell\in[t]}\frac{|S\triangle T_{i,\ell}|}{n-1}.
```

**Proposition.** For each fixed $t,\varepsilon>0$ there is a positive constant $c$ such that if $M$ has density at least $1/2+\varepsilon$ in sufficiently large dimension, then

```math
\Delta+\frac{|M\setminus E(H)|}{n2^{n-1}}\ge c
```

for every square-free $H$ on the cube and every choice of the centers.

For direction $i$, give every other coordinate $j$ its membership vector in the $t$ sets $T_{i,\ell}$ as a type. For a uniformly sampled triple of directions, consider the event that $j,k$ have the same type relative to $i$ and $a_i(x)\ne a_i(x^{j,k})$. Choose a closest center separately for every support $S$. If $j,k$ have the same type, they occur with even parity in that center. Occurring with odd parity in $S$ therefore requires at least one of them to lie in the symmetric difference from the center. The probability of that latter event is at most twice the normalized distance from the center by the union bound. The Fourier disagreement formula shows that the event under consideration has probability at most $8\Delta$.

Choose a random coordinate face with $L$ free directions. Here $L$ will be fixed as a function of $t,\varepsilon$. Test the event above for all ordered triples of distinct free directions and for every vertex of the face. The probability of any failure is at most $8\cdot 2^L L(L-1)(L-2)\Delta$ by averaging the number of failures and applying the union bound. In a face with zero failures, the selector in direction $i$ is invariant under a transposition of any two other free coordinates having the same type relative to $i$. If the bits agree, the transposition fixes the vertex. If they differ, it flips the two bits, where the zero-failure property applies.

Order the free directions. Color the pair $i<j$ by the type of $j$ relative to $i$ and the type of $i$ relative to $j$, in that order. There are at most $2^{2t}$ colors. Choose $K$ sufficiently large for the [ordered count bound](directional-polynomial-selectors.md#rules-based-on-counts-on-either-side-of-a-coordinate) at excess $\varepsilon/4$. Greedily partition the free directions into disjoint monochromatic blocks of size $K$, leaving fewer than the multicolor Ramsey number for such a block. Take $L$ sufficiently large that the leftover fraction is at most $\varepsilon/4$. Within each block, all coordinates before $i$ have the same type relative to $i$, and all coordinates after $i$ have the same type relative to $i$. In every parallel slice of the block, transposition invariance makes the selector an ordered count rule.

If the random face also contains no edge of $M\setminus E(H)$, the restriction of $M$ to it is square-free. Each ordered count slice has density at most $1/2+\varepsilon/4$. Averaging over the blocks and allowing full density in the leftover directions bounds the density of $M$ in the face by $1/2+\varepsilon/2$. The probability that the face contains a deleted edge is at most $L2^{L-1}|M\setminus E(H)|/(n2^{n-1})$, by edge averaging. The mean density of $M$ over the random faces equals $p$. If $p\ge1/2+\varepsilon$, at least an $\varepsilon/2$ fraction of the faces must fail at least one test. Combining the failure probabilities proves the proposition.

### Half density is compatible with spread-out spectra

Take $1\le i\le n$ and set $a_i=(1+\chi_{[i-1]}f_i)/2$, where $f_i$ depends only on the bits after $i$. For $i=1$, take $f_1$ to be a nonconstant parity on the suffix, so that all directions have density exactly one half for $n\ge2$. Every square in directions $i<j$ is broken because flipping $i$ changes the sign of $\chi_{[j-1]} f_j$ and interchanges the two outcomes in direction $j$.

For $i\ge2$, pair the suffix bits, leaving at most one unpaired, and take $f_i$ to be the product of the signs $(-1)^{uv}$ on its disjoint pairs $(u,v)$. Each pair sign has four Fourier coefficients of equal magnitude $1/2$. Thus one quarter of the indicator's squared Fourier mass is uniformly distributed over supports consisting of the prefix and an arbitrary subset of the paired suffix bits. For $2\le i\le n/2$, this suffix set has size at least $n/2-1$. The fraction of that support family within distance $n/8$ of any fixed center is exponentially small in $n$. Indeed the number in the ball is at most the sum of binomial coefficients up to $n/8$ on a ground set of size at least $n/2-1$, whereas the total is the full binomial sum. A bounded number of balls also misses all but an exponentially small fraction. These square-free graphs have $\Delta$ bounded below for every fixed number of centers.

## An exact bound from an ordering of the directions

The following condition permits completely arbitrary dependence on later bits. Fix an order and let $\rho_i(y)$ be the mean of $a_i$ over earlier coordinates, conditional on the suffix $x_{>i}=y$. For $0\le\delta\le1/2$, call a suffix intermediate for $i$ when $1/2+\delta<\rho_i(y)<1-\delta$. For every square-free $H$,

```math
p\le \frac12+\delta+\frac1{2n}
   +\frac1{2n}\sum_{i=1}^n\Pr_y\{y\text{ is intermediate for }i\}.
```

In particular if each $\rho_i(y)$ is at most half or equals one, then $p\le1/2+1/(2n)$. This includes selectors that, at every fixed suffix, use any single balanced Boolean label of the preceding bits. The first direction, with no preceding bits, can use any suffix rule. Thus this exact bound also allows the spread-out spectra above.

To prove it, restrict to a face with the first $j$ directions free and suffix $y$. Write $D_j(y)$ for the retained edge count divided by $2^{j-1}$. Its contribution from direction $j$ is $\rho_j(y)$, and the rest is the average of the two $D_{j-1}$ values in the facets. When $\rho_j(y)\le1/2+\delta$, add this bound to the inductive estimate for the averaged facets. When the suffix is intermediate, allow an additional $1/2$ in this step.

When $\rho_j(y)\ge1-\delta$, use the square constraint directly. The common retained graph of the two facets has each edge incident to an absent vertical slot. It has at most $(j-1)(1-\rho_j(y))2^{j-1}$ edges since every absent slot is incident to at most $j-1$ base edges. The sum of the two facet edge counts is at most the number of base edges plus the common count. Dividing by $2^{j-1}$ shows that the lower directions contribute at most $(j-1)(1/2+\delta)$ to $D_j(y)$. Including direction $j$ gives at most $j(1/2+\delta)+1/2$. This also handles the starting case $j=1$, where $D_1(y)\le1$.

Induction therefore bounds $D_j(y)$ by $j(1/2+\delta)+1/2$, plus one half the expected number of intermediate suffixes encountered when successively fixing free bits from right to left by independent fair choices. At the root, divide by $n$ to obtain the stated inequality. A fixed density excess above half forces an intermediate suffix with positive average probability in every ordering. The result leaves open how to exploit that condition in unrestricted extremizers.

### Direction rules with arbitrarily oriented dependencies

Here is a consequence allowing cyclic dependencies and arbitrary nonlinearity. Fix $t$. For each direction $i$, mark a subset $S_i$ of its other directions. Allow the edge rule to use every bit outside $S_i$ individually and $t$ parity sums of chosen subsets of $S_i$. Each direction can use its own choices of subsets and arbitrary acceptance. Suppose for every pair $i,j$ at least one of $j\in S_i$ or $i\in S_j$ holds. Then square-free models of this form have density at most $1/2+o(1)$, and an excess by a fixed amount requires a positive fraction of deletions. The conclusion also holds asymptotically when only an $o(1)$ fraction of pairs fail the condition.

Order the directions arbitrarily at first. For $i<j$, color the pair by the two membership vectors of $j$ in the sums for $i$ and $i$ in the sums for $j$, using a special symbol for directions outside the corresponding marked set. There are at most $(2^t+1)^2$ colors. Take a monochromatic block of $K$ directions. If the second entry is a membership vector, every earlier direction in the block belongs to the marked set of a later direction and enters its parity sums with the same vector. Hence for each fixed suffix the selector depends on earlier bits only through their common parity. If only the first entry is a membership vector, reverse the order. In either case, every square-free slice on this block has density at most $1/2+1/(2K)$ by the ordered density bound.

For the quantitative conclusion, choose $K$ large, then fix $L$ large enough that any $L$ directions can be greedily partitioned into these monochromatic blocks apart from an arbitrarily small leftover fraction. Test a uniform coordinate face of dimension $L$. It contains no failing pair with probability at least one minus $\binom{L}{2}$ times the failing pair fraction in the ambient cube. If it also contains no deleted edge, its model is square-free and the block bounds apply. The probability of a deleted edge is at most $L2^{L-1}$ times the ambient deletion fraction. Since the expected face density is the original model density, any fixed excess over one half requires a positive sum of these two error fractions. This proves the claims.
