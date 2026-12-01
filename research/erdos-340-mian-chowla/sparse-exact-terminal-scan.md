# Exact sparse terminal scans with prescribed early marks

Worker 1, 2026-12-01. Written partial result for [Erdős #340](https://www.erdosproblems.com/340), pending independent review.

The dense terminal examples leave open the corresponding behavior near the cubic-rank exponent. An adaptation of [Ruzsa's small maximal Sidon construction](https://rexresearch1.com/ErdosMath/Analytic%20and%20Elementary%20Number%20Theory%20A%20Tribute%20to%20Mathematical%20Legend%20Paul%20Erdos.pdf#page=28) gives a Sidon seed respecting any prescribed fixed initial Sidon segment, from which the full greedy scan through a terminal interval of length proportional to its endpoint still has cube-root counting exponent. The changes to the lifting argument enforce earlier witnesses and compatibility with the prescribed marks.

**Proposition.** Let $P\subseteq[1,L]$ be a fixed integer Sidon set. For all sufficiently large primes $p$ put $M=\lfloor p^3/(C_P\log p)\rfloor$ for a sufficiently large constant $C_P$. There is an integer Sidon seed agreeing exactly with $P$ on $[1,L]$, with last mark in $[8M/9-O(p^2),8M/9]$, whose ordinary greedy extension through $M$ has $O_P((M\log M)^{1/3})$ marks. The full chronological rule applies to every integer after the seed's last mark. The extension has at least $\Omega(M^{1/3})$ marks by counting its earlier witnesses over that terminal interval.

## A modular seed avoiding conflicts

Use the same cyclic Ruzsa set $B$ of size $p-1$, now in the quotient of order $Q=p(p-1)$. For large $p$ the set $P$ is cyclic Sidon modulo $Q$, as its pair sums are ordinary small integers. Delete $B\cap P$ in the quotient. Delete also the participating vertices of $B$ from every modular conflict involving $P$ and at most two distinct vertices of $B$. There are only $O(\lvert P\rvert^3+1)$ such vertices. A single vertex satisfies one of a bounded number of equations of form $v=r$ or $2v=r$ for each choice of up to three prescribed terms. The latter has at most two residue solutions. Two vertices satisfy either a prescribed sum or difference, with uniqueness in $B$, or $2u-v=z$ for a prescribed $z$. The quadratic computation in [fixed-prefix coverage](fixed-prefix-coverage.md#the-conflicts-from-the-prefix) gives at most two ordered pairs in the last case.

The remaining conflicts form a hypergraph of triples with maximum incidence degree at most $2\lvert P\rvert$. Indeed for each prescribed $z$, a fixed available vertex can play the negative role in at most one conflict and the positive role in at most one, by modular uniqueness of sums or of nonzero ordered differences. The graph joining vertices in a common triple thus has degree at most $4\lvert P\rvert$.

For any target residue $r\notin B\cup P$, the [pair chart](seed-sensitivity.md#ordered-witness-pairs-modulo-the-ambient-length) gives $p+O(1)$ ordered representations $r=b+c-a$ in $B$. Equality of the two positive marks occurs at most twice, by setting the chart coordinate $v=u$ and solving a quadratic. The negative mark is distinct from both positives because $r\notin B$. Each mark is in at most two distinct unordered witnesses, so we can choose $\gg p$ vertex-disjoint triples. The initial deletions spoil only $O(\lvert P\rvert^3+1)$ of them. A surviving witness triple can itself be a conflict with a prescribed $z$ only after changing the negative role, since $z\ne r$. The change implies $2b=r+z$ or $2c=r+z$ modulo $Q$, spoiling at most two disjoint triples for each $z$.

Select the remaining vertices with independent fair coins, and retain each selected vertex if no fully selected conflict triple contains it. A safe witness survives if we select all three of its vertices and no other vertices in their closed conflict-graph neighborhoods. That event has probability at least $2^{-3(4\lvert P\rvert+1)}$. Choose a constant fraction of the disjoint witnesses with disjoint neighborhoods as in [fixed-prefix coverage](fixed-prefix-coverage.md#retaining-a-disjoint-witness-family). A Chernoff bound followed by a union bound over all $Q$ target residues gives a deterministic choice of residue set $B'\subset B$ with $P\cup B'$ cyclic Sidon and $\gg_P p$ pairwise disjoint witnesses in $B'$ for each $r\notin B\cup P$.

## Causal lifting and the exact greedy extension

Let $R=\lfloor8M/9\rfloor$ and lift each available residue in $B'$ independently and uniformly into $[R/8,R]$. Set one available residue's lift deterministically to its largest representative at most $R$. This ensures the seed's last mark is at least $R-Q$, and removing the witness containing that one residue costs at most one per disjoint family. The lifted marks together with $P$ form an integer Sidon set by the cyclic Sidon property and the distinct residues.

For any integer $x\in[R-Q,M]$ with residue outside $B\cup P$, take its disjoint modular witnesses. For one witness require that the lift of $a$ falls in $[R/8,R/4]$ and the lift of $b$ in $[R/2,5R/8]$. These events have probabilities bounded below absolutely because $R/Q\to\infty$. The required lift of the third mark is $c=x+a-b$. It has the prescribed residue and lies between $R/2-Q$ and $7R/8+2$, hence in the sampling interval for large $p$. It is smaller than $x$, as are the first two marks. Its conditional probability is $\gg Q/M$. For a fixed $x$, disjoint witnesses have independent success events. By the choice of $M$, the probability that they all fail is at most
```math
\exp(-c_P pQ/M)\le p^{-5}
```
if $C_P$ is large enough. A union bound over the entire terminal interval gives a lift that makes every such omission causally blocked by the seed.

Run the true greedy rule after the last seed mark. No integer outside the residue set $B\cup P$ can be newly accepted by $M$, since its seed witness remains present. If a residue class contains $d$ accepted marks through $M$, its least mark gives $d-1$ distinct positive differences divisible by $Q$. These differences are all distinct even across residue classes. The total number of marks is therefore at most
```math
\lvert B\cup P\rvert+\lfloor(M-1)/Q\rfloor=O_P(p).
```
Every omitted point in the terminal interval has a witness, and at most the cube of the number of marks can be explained. This gives the lower bound in the proposition.

## A slowly growing actual prefix

The modular argument still works with the first $k=\lfloor(\log_2\log p)/24\rfloor$ marks of Mian–Chowla. Their largest mark is $O(k^3)$, and the modular deletions cost $O(k^3)$ vertices. Closed neighborhood selection gives $\gg p/(k+1)^2$ independent witness events, each with probability at least $2^{-3(4k+1)}$. Their mean is $\gg p/\log p$. Chernoff and the same union bound now supply that many disjoint witnesses for every target residue. Taking $M=\lfloor p^3/(C(\log p)^2)\rfloor$ compensates for the loss in the causal lifting step. The counting exponent remains one third.

The prescribed initial segment and the exact terminal scan coexist with an uncontrolled interval of values inside the seed. Thus this construction does not produce a prefix of the unrestricted Mian–Chowla sequence or refute its proposed growth exponent.

## The dense counterpart with an exact terminal rule

The [bounded-exception repair](bounded-late-exceptions.md) gives the other endpoint with the same fixed or slowly growing prescribed prefix. Above $M/2$ its $O((k+1)^4)$ exceptional values leave an integer subinterval of length $\gg M/(k+1)^4$ containing no exceptions.

The repair has many marks in every interval of that length. In the univariate Ruzsa coordinate $u$, impose all the tests $D_z(u)$ being nonresidues. Their simple zero pairs are disjoint and avoid $0$. A nonempty quadratic product has a simple root away from the divisor of the multiplicative phase coordinate $u$. As before a nontrivial additive phase has a simple pole at infinity. The complete character bounds and one interval Fourier expansion therefore count
```math
2^{-k}(p+O(k))\lvert J\rvert/M+O((k+1)\sqrt p\log M)
```
such marks in any interval $J$. Dropping the $O(k^2)$ two-element conflict vertices gives protected marks, all kept by the repair. For fixed $k$ or $k\le\lfloor(\log_2\log p)/24\rfloor$, each quarter of the exception-free interval contains $p^{1-o(1)}$ protected marks, with $\gg_P p$ when $k$ is fixed. Here $M=p(p-1)$ for the dense construction.

Take the seed to be the repaired prefix through a mark in the first quarter of this interval. Every omitted integer between its last mark and the end of the interval has an earlier witness in the repair. The true greedy rule from this seed therefore reproduces the repair through the interval, including the protected marks in its final half. This gives an exact dense terminal scan, with $M^{1/2+o(1)}$ marks in a terminal interval of length $M^{1-o(1)}$. Together with the sparse construction, this rules out distinguishing the two exponents from agreement with a slowly growing true initial segment and exact greed over a long late interval alone. The uncontrolled intermediate part of each seed is essential to this limitation.
