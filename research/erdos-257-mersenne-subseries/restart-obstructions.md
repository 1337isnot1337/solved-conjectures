# Two obstructions to certifying one fixed target

The [full-weight carry argument](full-series-carries.md) gives a right endpoint of order $N^{1+\delta}$ for every large initial zero run $N$. Two attempts to continue the same path indefinitely have the following limits.

## Worst-case reset gaps exceed every linear bound

Let $Y(r)$ be the largest length of a string of consecutive integers each divisible by some prime at most $r$. Equations (1.2)–(1.3) of Ford, Green, Konyagin, Maynard and Tao prove the lower bound below. Here $\log_j$ denotes the $j$-fold iterated logarithm. [Long gaps between primes](https://arxiv.org/pdf/1412.5029).

```math
 Y(r)\gg r\log r\,\frac{\log_3 r}{\log_2 r}.
```

Throughout such a string $d_r(i)\ge1$. At any position with at least three terms of the string remaining, $U_r(i)\ge 1/2+1/4+1/8>3/4$. In fact the entire string is a saturated cap window in Hong's sense for $r\ge3$: start the backward recursion with $g_{e+1}=\lfloor(r-1)/2\rfloor\ge1$ and induction gives $g_i=\lfloor(d_r(i)+g_{i+1})/2\rfloor\ge1$ throughout. This supplies a superlinear lower bound on the maximum saturated length and on worst-case gaps between strong resets, alongside the [polynomial upper bound](polynomial-reset-gaps.md). The CRT location of the string may be extremely large compared with $r$. It gives no comparable lower bound specifically in $[k,2k]$ when $r$ is proportional to $k$.

## Period of a hypothetical rational support

Another idea is to remove an old prefix exactly, start the carry argument again and wait for the binary phase of its rational value to repeat. Write $F_x=A\cap[1,x]$ and $L_x=\mathrm{lcm}(F_x)$, taking the empty least common multiple as one. Cook's finite denominator-order theorem identifies $L_x$ with the binary period of the prefix sum, with period one allowed for integers. Also the reciprocal-summable support theorem implies $\sum_{a\in A}1/a=\infty$ for an infinite rational example. [Cook's result register](https://wcook04.github.io/practical-formal-verification/maths/documents/results.html), [reciprocal-summable support theorem](https://github.com/wcook04/plectis-erdos/blob/main/docs/papers/full-text/erdos-257-mersenne-support-subseries.md).

**Period growth.** For each fixed $0<c<1$, every such counterexample would have arbitrarily large $x$ for which

```math
 \log L_x>x^{c\log_3 x/\log_2 x}.
```

Here is a counting proof using the standard smooth-number estimate. Suppose instead that $\log L_x\le y(x)=x^{c\log_3 x/\log_2 x}$ eventually. Map the distinct prime divisors of $L_x$, in increasing order, to the initial segment of all primes of the same cardinality. Extend the map to divisors by preserving prime exponents. Each image prime is at most its preimage, so this injection sends divisors at most $x$ to integers at most $x$. Its largest image prime is $O(\log(2L_x))$ because the product of the image primes is at most $L_x$ and Chebyshev's lower bound applies to its logarithm. Thus $|F_x|\le\Psi(x,Cy(x))$, where $\Psi$ counts integers with all prime factors below its second argument.

Put $u=\log x/\log(Cy(x))\sim\log_2 x/(c\log_3 x)$. In this range the smooth-number asymptotic is $\Psi(x,Cy(x))=(1+o(1))x\rho(u)$, and $\log\rho(u)=-(1+o(1))u\log u$. This gives $|F_x|\le x(\log x)^{-1/c+o(1)}$. Partial summation then gives a convergent reciprocal series, a contradiction. [Hildebrand's uniform theorem](https://doi.org/10.1016/0022-314X(86)90013-2), [Hildebrand–Tenenbaum, equations (1.8) and section 2](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.101.pdf).

The constant one is the boundary for what reciprocal divergence alone can force in this estimate. For each $c>1$, let $A$ contain the sufficiently large integers $n$ whose largest prime factor is at most $y(n)$. Choose a constant $0<\gamma<1$ with $c\gamma>1$. For large $x$, monotonicity gives $|F_x|\ge\Psi(x,y(x^\gamma))-x^\gamma$. The same smooth-number asymptotic gives $|F_x|\ge x(\log x)^{-1/(c\gamma)+o(1)}$. Partial summation from this lower bound proves divergence. On the other hand $\log L_x\le\pi(y(x))\log x\le y(x)\log x$. Taking any $c$ strictly between one and a prescribed larger constant gives the claimed first-order boundary. This example only tests the strength of the counting argument.

Waiting a whole prefix period therefore has no uniform guarantee on the polynomial length scales of the carry construction. This leaves open a return to a favorable binary phase considerably earlier than the full period.
