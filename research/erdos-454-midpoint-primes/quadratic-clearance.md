# Midpoint-convex primes with simultaneous quadratic clearance

Let $p_n$ be the prime of index $n$. There are infinitely many indices $n$ at which, **simultaneously for every** $1\le i\lt n$,

```math
p_{n+i}+p_{n-i}-2p_n>
n\left((1+t)\log(1+t)+(1-t)\log(1-t)\right)\ge i^2/n,
\qquad t=i/n.
```

At these same centers any radius witnessing a margin at most $K$ must be strictly less than $\sqrt{Kn}$. In particular every radius $i\ge w(n)\sqrt n$ has margin tending uniformly to infinity for any $w(n)\to\infty$. The small radii at these centers still matter for [Erdős #454](https://www.erdosproblems.com/454). The statement for every sufficiently large center with a much larger cutoff is a different result. [Previous growing-window analysis](https://www.erdosproblemaday.com/report/454)

## Proof

Subtract the deterministic curvature before taking the lower convex hull. Set $u_n=p_n-n\log n$. The prime number theorem in its standard second-order form gives $u_n/n=\log\log n-1+o(1)\to\infty$. For any slope $s$, the minimum of $u_m-sm$ is attained. Outside the countable set of slopes between pairs of points it is attained uniquely. The minimizing index goes to infinity with $s$, since each fixed finite initial segment eventually loses to its next index. At any such unique minimizer $n$, the symmetric second differences of $u$ are strictly positive at **all** admissible radii.

Adding back $n\log n$ gives the first inequality. The function of $t$ in parentheses has value and first derivative zero at zero and second derivative $2/(1-t^2)\ge2$, giving the second inequality. More generally the same proof subtracts any $h(n)$ for which $p_n/n-h(n)/n\to\infty$ and transfers its full midpoint differences at a common sequence of centers.

Pomerance's original unbounded-slope argument gives strict positivity, and McNew studies the lower hull and the unweighted midpoint margin. The estimate above retains the explicit curvature of $n\log n$ at the selected centers. [Pomerance, The prime number graph](https://math.dartmouth.edu/~carlp/PDF/paper19.pdf) · [McNew, The convex hull of the prime number graph](https://www.nathanmcnew.com/Convex.pdf)
