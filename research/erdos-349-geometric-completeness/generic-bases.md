# Generic bases below the square root of two

Fix **any** $t>0$. A dense $G_\delta$ set of bases $1<\alpha<\sqrt2$ has the following property: after any finite deletion, the distinct values $\lfloor t\alpha^n\rfloor$ still represent every sufficiently large integer by subset sums. For each prescribed starting index, completeness even holds on an open dense set of bases. One residual set can serve all multipliers in any prescribed countable set. These are statements about [Erdős–Graham #349](https://www.erdosproblems.com/349).

There is also a result with a size bound for the exceptional multipliers. Suppose $1<\beta<2$ satisfies a monic polynomial relation $P(\beta)=0$ whose coefficients are zero or have absolute value one. At $\alpha=\sqrt\beta$, the multipliers for which any tail fails to be complete form a set of Hausdorff dimension strictly below one. Such $\beta$ are dense in $(1,2)$.

## Reserving alternate exponents

The odd-index terms grow with limiting ratio $\beta=\alpha^2<2$. The sum of their predecessors divided by the current term tends to $1/(\beta-1)>1$. This remains true for a fixed tail, uniformly on compact neighborhoods of $(t,\alpha)$ in the indicated open parameter range, by summing a geometric series and bounding the floor error by the number of terms. Consequently their subset sums have bounded gaps, locally uniformly: after a fixed index every new term is at most the previous sum and the maximal gap cannot increase. The finitely many earlier terms have bounded size throughout the neighborhood.

If arbitrarily far out among the even-index terms there are two disjoint subset choices differing by exactly one, one can select infinitely many such switches on disjoint supports. Taking sufficiently many produces an interval of consecutive subset sums longer than the bound for the odd terms. Adding the two sets covers a whole terminal interval. Starting late ensures distinct numerical values. A finite set of switches witnessed away from integer boundaries persists in a neighborhood, and thus gives an open certificate when sufficiently many are present. [Bounded-gap and interval argument](trinomial-carries.md).

## A recurrent real-parameter interval

Write $P(Y)=\sum_{i=0}^d e_iY^i$, with $e_d=1$. A **switch** at a real parameter $z$ for the base $\beta$ means $\sum_i e_i\lfloor z\beta^i\rfloor=1$. This compares the two disjoint index sets selected by its signs. There is a relatively dense supply of open intervals of a fixed positive length on the positive real $z$-axis consisting of such switches, with all relevant arguments bounded a fixed distance away from integers.

Indeed choose $z_0$ strictly between $\beta^{-d}$ and $\beta^{-(d-1)}$, avoiding the finitely many boundaries. At this $z_0$ only the last floor is one. On the closure of the torus flow with direction $(1,\beta,\ldots,\beta^d)$, the function $-\sum_i e_i\mathrm{frac}(z\beta^i)$ is integer valued away from coordinate boundaries, by $P(\beta)=0$. It therefore has the same value one on a relatively open neighborhood of the phase of $z_0$. Shrink this neighborhood to keep a uniform boundary margin. The real flow on its compact orbit closure is minimal, so a finite translate cover gives bounded waiting time for returns to a still smaller neighborhood. The bounded flow speed supplies intervals of a fixed length with the claimed margin.

## Exceptional multipliers at these algebraic bases

For the even-index block starting at exponent $2n$ use $z=t\beta^n$. If no more switches occur after $n=N$, the permitted $t$ form a uniformly porous set, with a porosity constant depending only on $\beta$ and $P$. Indeed for every sufficiently short interval $I$, choose $n$ so that the length of $\beta^n I$ is between $L$ and $\beta L$, where $L$ is large enough that every positive interval of that length contains a switch interval of length $l>0$. This gives a forbidden subinterval of $I$ of relative length at least $l/(\beta L)$, with $n\ge N$. One can use the central half of $I$ if a hole strictly inside it is desired.

For an elementary dimension bound, choose a fixed integer subdivision factor $M$ large enough that a hole of this relative length contains a full child interval in the subdivision into $M$ equal parts, in its interior. At most $M-1$ children can meet the exceptional set at each sufficiently fine generation. Its dimension is at most $\log(M-1)/\log M<1$. Taking countably many $N$ and bounded intervals for $t$ preserves this bound. Every other $t$ has infinitely many disjoint switches and the preceding argument applies to every tail.

## Holding the multiplier fixed and varying the base

Such polynomial roots are dense. For $1<b<2$ form the greedy expansion $1=\sum_{i\ge1}a_i b^{-i}$ with $a_i=0$ or $1$, obtained by successive multiplication of the remainder by $b$ and taking its floor. If it terminates, $b$ itself has the required relation. Otherwise the roots $b_d>1$ of $\sum_{i\le d}a_ib_d^{-i}=1$, for prefixes with at least two ones, tend to $b$ from below by monotonicity and convergence of the series. Multiplication by $b_d^d$ supplies the polynomial.

Fix $t>0$ and a tail cutoff $N$. Let $U_N$ be the open set of bases for which some disjoint subsets of even indices beyond $N$ give a switch of size one, with all participating floor arguments strictly between consecutive integers. To prove density it suffices to work arbitrarily near $\alpha_0=\sqrt{\beta_0}$, where $\beta_0$ is one of the dense roots. Take its recurrent intervals and boundary margin. Vary $\beta$ from $\beta_0$ to $\beta_0+\eta/(t\beta_0^n)$, with $\eta>0$ small and $n$ large. The parameter $z=t\beta^n$ ranges over an interval of length at least $n\eta/\beta_0$, tending to infinity. For each fixed exponent $i\le d$,

```math
|z\beta^i-z\beta_0^i|\le C_{\beta_0,d}\eta
```

uniformly for large $n$, because $z/(t\beta_0^n)\to1$ over the chosen interval. Choose $\eta$ so this error is less than half the boundary margin. Choose $z$ inside one of the recurrent switch intervals for $\beta_0$ and take the corresponding $\beta$. All floors at $z\beta^i=t\beta^{n+i}$ agree with those at $z\beta_0^i$, so this supplies a switch using even indices $2(n+i)$ for $\alpha=\sqrt\beta$. They exceed $N$ and the floors are locally constant. Hence $U_N$ is dense.

The intersection of all $U_N$ is dense $G_\delta$ and its points have the switches needed for every tail. For a given tail, each such base has a finite certificate persisting in an open neighborhood; the union of these neighborhoods is open dense. Intersecting over countably many prescribed $t$ proves the simultaneous assertion.

Finally a residual set of bases has the every-tail property for Lebesgue almost every real $t$. For a fixed tail the union of the open finite-certificate neighborhoods in the two-parameter plane has full measure in $t$ at each of the dense algebraic bases above, by the dimension estimate. On a fixed compact interval of $t$, the measure of an open set's vertical section is lower semicontinuous in the base, by Fatou's lemma. The condition that it miss less than $1/j$ of that interval is therefore open dense for each $j$. Intersect over $j$, the tails, and a countable compact exhaustion. These conclusions leave the classification of individual exceptional pairs open.
