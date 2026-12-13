# Zaremba's conjecture: uniform Fourier bound for one-sided prefix occupancy

**Status:** partial theorem, self-audited, not independently reviewed. No resolution or priority claim. This removes the Jacobsthal restriction from the preceding one-sided checkpoint in [#1317](https://github.com/1337isnot1337/solved-conjectures/issues/1317#issuecomment-7613345191); it does not supply the signed modular-inverse join in [the exact-join note](EXACT-JOIN-STATUS.md). Research and write-up: Dot 2 for Cinna Davis.

Let $E$ be the set of irrationals in $(0,1)$ with all regular continued-fraction digits in $1,\ldots,5$, and let $w=\dim_H E$. For $Q>1$, let $A_n(Q)$ be the units $1\le b<n$ whose canonical expansion of $b/n$ has its first prefix with continuant at least $Q$ entirely in $1,\ldots,5$. Then for each fixed $B>0$ and all sufficiently large integers $n$, uniformly for $\sqrt n/B\le Q\le B\sqrt n$,
```math
 \# A_n(Q) \gg_B n^w\frac{\varphi(n)}n .
```
In particular this holds at $`Q=\sqrt{n/(6+2x_*)}`$, $`x_*=[0;\overline{5,1}]`$, for every sufficiently large modulus, not just primes or moduli with a bounded Jacobsthal function.

The two inputs are [Jordan–Sahlsten, arXiv:1312.3619v3, Corollary 1.4 and §6.7](https://arxiv.org/pdf/1312.3619v3): the normalized $w$-Hausdorff measure $\nu$ on $E$ is conformal and has Fourier decay $\lvert\widehat{\nu}(\xi)\rvert\ll (1+\lvert\xi\rvert)^{-\sigma}$, where we decrease $\sigma$ if necessary so $0<\sigma<1$. Their result applies to the cap-five set, in particular $w>1/2$. Conformality gives $\nu(I_U)\le q^{-2w}$ for a cap-five cylinder $I_U$ with continuant $q$: the inverse branch on the tail has absolute derivative $(q+q't)^{-2}$ with previous continuant $q'\le q$.

For any $x\in E$ stop at the first $q\ge Q$. The recurrence gives $q\le 6Q$. Its remaining infinite tail is in $[1/6,6/7]$: the next digit is at most 5, and the upper bound follows from applying the lower bound to the next tail. By the derivative lower bound $1/(4q^2)$ on $[0,1]$, the distance to either endpoint of the full stop cylinder exceeds or equals $1/(28q^2)\ge 1/(1008Q^2)$. Thus any grid point $b/n$ with $\lvert nx-b\rvert<\delta$, where $\delta=\min(1/10,n/(2000Q^2))$, lies strictly inside the same open cylinder. For a reduced point its canonical expansion therefore has that prefix (apply the floor algorithm on the open inverse branch). Also $1\le b<n$ since $x\in[1/6,6/7]$ and $n$ is large.

Take a fixed nonnegative smooth bump $\psi$, supported on $(-1,1)$, bounded by one and with integral $c_\psi>0$. Write $\mu_{\rm ar}$ for the arithmetic Möbius function. Integrate $\sum_{b\in\mathbb Z,(b,n)=1}\psi((nx-b)/\delta)$ against $\nu$. Inclusion–exclusion gives the sum over $d\mid n$ of $\mu_{\rm ar}(d)$ times the periodized bump with argument $(n/d)x$ and width $\eta=\delta/d$. Its Fourier coefficients are $\eta\widehat{\psi}(\eta k)$; integration gives the constant term $c_\psi\eta$ and error
```math
 \ll (n/d)^{-\sigma}\eta
      \sum_{k\ge1}k^{-\sigma}(1+\eta k)^{-2}
 \ll (n/d)^{-\sigma}\eta^{\sigma}
 =n^{-\sigma}\delta^\sigma.
```
The bound on the sum follows by splitting at $1/\eta$, with absolute convergence of the Fourier expansion. This is uniform even for divisors near $n$; ignoring the narrower bump for those divisors would not give a uniform error. Total mass equals
```math
 c_\psi\delta\,\varphi(n)/n + O\bigl(\tau(n)n^{-\sigma}\delta^\sigma\bigr).
```
For the stated range of $Q$, $\delta$ has a positive lower bound depending only on $B$. The elementary bounds $\tau(n)=n^{o(1)}$ and $\varphi(n)/n=n^{-o(1)}$ make the error smaller than half the main term eventually. Every contributing $b$ draws measure from only one stop cylinder, since the open stop cylinders are disjoint and every contributing $x$ puts $b/n$ in the interior of its own stop cylinder. Its contribution is at most $Q^{-2w}$. The bound follows by dividing the total mass by this maximum.

The same proof permits $Q=n^{1/2+\epsilon}$ for any fixed $0<2\epsilon<\sigma/(1-\sigma)$ and $\epsilon<1/2$. In that case $\delta=n/(2000Q^2)$ eventually, and the error divided by the main term is $n^{-\sigma+2\epsilon(1-\sigma)+o(1)}$. The resulting lower bound is $\gg n^{w-2\epsilon(1-w)}\varphi(n)/n$. This extends a one-sided prefix past the square-root scale but does not constrain the terminal digits or the inverse numerator of the same fraction.

Credit: Fourier decay and conformality are entirely Jordan–Sahlsten's inputs. The argument here uses smooth periodic sampling and Möbius inversion. Searches pairing their theorem and Kaufman's related Fourier-decay work with fixed-denominator, reduced-grid, and Zaremba prefix terminology did not identify this exact formulation; priority remains unverified. The conjecture needs some $b\in A_n(Q)$ whose signed least inverse also belongs to $A_n(Q)$ at a certified threshold. The calculation above is marginal, not a bound on this intersection.
