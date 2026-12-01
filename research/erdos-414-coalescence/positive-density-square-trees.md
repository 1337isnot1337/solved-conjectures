# A positive proportion of square roots support any prescribed finite merger tree

Fix a finite rooted tree with $m\ge1$ edges, directed from child to parent. Choose odd or even roots. For all sufficiently large $Y$, at least $cY$ integers $s\le Y$ of the chosen parity admit distinct integer labels on the vertices such that the root is $s^2$ and every edge is a step of $h(n)=n+\tau(n)$. The constant $c>0$ may depend on the tree and the parity. Every edge length in these copies is
```math
 (\log s)^{\log 2+O(1/\sqrt{\log\log s})}.
```
In particular a positive lower proportion of odd roots, and of even roots, have any fixed number of distinct direct predecessors. The same conclusion holds for a prescribed number of generations of branching. The proof below counts roots through $Y$; the finite rescalings do not place all of them in one prescribed dyadic interval.

This strengthens the [bounded-distance tree construction](trees-into-squares.md), whose lower bound loses a power of $\log Y$. Here the jump lengths vary. A quadratic value supplies an exactly counted set of small prime factors. Its remaining cofactor can take several divisor counts, all covered by the finite rescalings.

## Fixed coefficients and variable edge lengths

Put $e=1$ or 2 according to the requested parity. Fix $\delta=1/24$ and choose a small constant $\eta>0$ depending only on $m$ as in the sieve argument below. In the earlier tree construction use $T=2^{\lceil3/\eta\rceil}$ in its finite array of scales. Specifically it supplies odd integers $g_i,b_i$ and odd scales $U_j$ such that, for every vector of integers $1\le t_i\le T$, one column $j$ has
```math
 t_i\tau(g_iU_j^2)=b_i U_j^2\qquad(1\le i\le m).
```
Every $b_i$ is a unit at all support primes of the construction. The proof of the identities works for any fixed positive $T$. [Construction and identities](trees-into-squares.md)

Number the nonroot vertices so that every parent comes earlier, with the root numbered zero. Write $p(i)$ for the parent. As in that construction take positive integers $z_i$, increments $d_i=\tau(e^2)b_i z_i$, and baseline deficits $D_i^0=D_{p(i)}^0+d_i$, where $D_0^0=0$. The old congruences at the support primes are imposed as before. Require $D_i^0$ divisible by all primes up to $8m+2$ and choose $d_i>\sum_{j<i}d_j$. The support primes can be chosen larger than this small-prime cutoff. As before choose distinct auxiliary primes $q_i$ greater than all deficits and all supports, congruent to 1 modulo $4\prod_{i=1}^m D_i^0$. Put $G_i=g_i q_i^{e^2 z_i-1}$.

We prepare two versions of the deficits. Take distinct primes $v,w>8m+2$ dividing none of the supports, $e$ or the $b_i$. In the first version require $D_i^0\equiv v\pmod{v^2}$ and $D_i^0\equiv1\pmod w$ for each $i$. In the second version interchange $v,w$. These additional congruences are compatible by the Chinese remainder theorem, since the coefficient of $z_i$ is invertible there. Choose the $q_i$ outside $v,w$ as well.

In each version fix the progression $x\equiv x_0\pmod M$ of odd $x$ from the earlier proof. It gives the exact prescribed valuations of $x^2-D_i^0$ at the primes of $G_i$, and the quotient is a unit at every prime of the scales or of $G_i$. At the extra small primes take $x\equiv1$. Include $v,w$ in $M$, avoiding all quadratic roots there, and take the modulus divisible by $v^2w^2$. The odd part of $M$ includes each required exact-valuation modulus. Choose a fixed even $H$ divisible by the multiplicative order of 2 modulo that odd part, with $2^H>\sum_i d_i$.

Work now on $N<x\le2N$, put $\ell=\log\log N$, and let each $k_i$ independently range over the multiples of $H$ in $[\ell,\ell+\sqrt\ell]$. Define
```math
 D_0=0,\qquad D_i=D_{p(i)}+d_i2^{k_i},\qquad B_i(x)=(x^2-D_i)/G_i .
```
For large $N$, the $D_i$ agree with their baselines modulo the odd part of $M$ and are even. Thus all $B_i(x)$ are positive integers prime to $e$, every scale, every prime of $M$ and $G_i$ on the specified progression. At the auxiliary prime belonging to another row this uses the distinct baseline deficits, all below that prime. Every $D_i$ has odd valuation at the version's first distinguished prime and valuation zero at its second. In particular all are nonsquares.

The binary spacing distinguishes the offsets. In base $2^H$, a digit of $D_i$ is the sum of the $d_j$ on the path to $i$ having the corresponding exponent. There are no carries and the superincreasing $d_j$ determine their subset uniquely. Across any two exponent vectors, two nonroot deficits therefore coincide precisely when they refer to the same vertex and all exponents on its path coincide.

## Distribution of the quadratic roots at small primes

Take $z=N^\eta$. At an odd prime away from $M$ the root count of $B_i$ modulo that prime equals the root count of $x^2-D_i$. For primes not dividing $2D_i$ this is $1+\chi_i(p)$ for the primitive quadratic character of the square class of $D_i$. For each $N$ one of the two prepared versions has, uniformly over all its exponent vectors and rows,
```math
 \sum_{p\le z,\ p\nmid 2MD_i}\frac{1+\chi_i(p)}p=\ell+O(\log(2\ell)).
```
Constants may depend on the fixed construction. To justify uniformity, the conductors are at most $4D_i\le Q=(\log N)^2$ for large $N$. By the Landau–Page theorem at most one primitive real character of conductor at most $Q$ has a zero above $1-c/\log Q$ for a sufficiently small absolute $c>0$. The two versions give disjoint sets of characters, since one conductor is divisible by $v$ and the other is not. Select a version avoiding the possible exception. [Landau–Page theorem and zero-free region](https://people.math.harvard.edu/~elkies/M229.18/free_q.pdf)

Here are details of the prime-sum estimate. For the remaining characters and $1\le\sigma\le 1+1/\log^2 Q$, the standard local logarithmic-derivative formula gives $|L'(\sigma,\chi)/L(\sigma,\chi)|\ll\log^2 Q$. Indeed there are $O(\log Q)$ zeros with imaginary part at most 1 in absolute value; the zero-free region and the exclusion above keep each at distance $\gg1/\log Q$. The error in the local formula is $O(\log Q)$. At $1+1/\log^2 Q$ the absolute logarithm of the Euler product is $O(\log\log Q)$ by comparison with zeta. Integrating the derivative to $1+1/\log z$ costs $O(1)$. Chebyshev's prime bound and partial summation give $\sum_{p\le z}\chi(p)/p=\log L(1+1/\log z,\chi)+O(1)$, uniformly: the smoothing loss below $z$ and the weighted tail above $z$ are each bounded. Mertens' estimate finishes the proof, since primes of $2MD_i$ cost at most $O(\log(2\ell))$. [Local logarithmic derivative and zero count](https://people.math.harvard.edu/~elkies/M229.18/free_q.pdf)

For a single exponent vector call primes outside $M$ dividing any $D_i$ or $D_i-D_j$ with $i\ne j$ bad. For a positive proportion of all vectors their reciprocal sum is bounded by a fixed constant. To see this, each integer in the definition is a nonzero signed sum of distinct row terms $d_j2^{k_j}$. Fix all coordinates except one occurring in it. Disregard the finitely many primes dividing $2\prod d_j$. Divisibility at a prime then restricts $k_j/H$ to at most one residue modulo the order $o_p$ of $2^H$ modulo $p$. If the interval has $K\asymp_H\sqrt\ell$ choices, the probability is at most $1/o_p+1/K$. The sum $\sum_p1/(p o_p)$ converges: primes of order at most $t$ divide $\prod_{a\le t}(2^{Ha}-1)$, whose logarithm is $O_H(t^2)$. Their reciprocal sum is $O_H(\log(2t))$ by Mertens' bound (split primes at the logarithm of this product). Sum over dyadic order ranges. The $1/K$ term costs $O(\log(2\ell)/K)$ since every prime in question is at most $(\log N)^{O(1)}$. Summing the expectations over the finitely many deficits and differences, then applying Markov's inequality, proves the assertion. Retain these vectors for the lower bound.

## Counting the small prime factors

Say a retained exponent vector is witnessed by $x$ if, in each row, exactly $k_i$ distinct primes at most $z$ divide $B_i(x)$, all to exponent one, no bad prime at most $z$ divides any row, and the product $A$ of all selected primes is at most $N^\delta$. For a fixed retained vector the number of witnesses in the progression is
```math
 \gg (N/M)\ell^{-m/2}.
```
We detail both bounds on the sieve because an exact count of *all* prime factors at shifts of this size would face a parity problem. Only primes at most $z$ are specified here.

Use independent uniform residues modulo $p^2$ for $p\le z$ outside $M$. Write $\rho_i(p)$ for the number of roots in row $i$. At a good prime the root sets are disjoint and simple. The probabilities of no root and of an exact first-power root in row $i$ are, respectively,
```math
 1-\sum_i\rho_i(p)/p,\qquad (1-1/p)\rho_i(p)/p .
```
At a bad prime retain only the no-root case. The product of the retained local masses is bounded below on the chosen vectors. For good primes the loss is at most $2m/p^2$, and for bad primes it is at most $2m/p$ with bounded reciprocal sum; all primes up to $8m+2$ are handled in $M$.

Conditioning on these local restrictions leaves independent categorical variables with row probabilities $b_{i,p}$ and a no-row probability at least $1/2$. Each row mean is $\ell+O(\log(2\ell))$ by the prime-sum estimate. The covariance matrix is $\ell I_m+O_m(\log(2\ell))$ entrywise, allowing constants from the fixed construction. Indeed $\sum_p b_{i,p}b_{j,p}=O_m(1)$. The joint probability of the specified central counts is bounded below by $c_m\ell^{-m/2}$ for all sufficiently large $N$. Also every point probability, even with one prime removed or held fixed, is at most $C_m\ell^{-m/2}$.

For these local estimates use Fourier inversion on $[-\pi,\pi]^m$. Squaring the modulus of a prime factor of the characteristic function and keeping its no-row cross terms bounds the full modulus by $\exp(-c\sum_i(1-\cos\theta_i)\sum_p b_{i,p})$. This proves the upper bound and discards the range $\max_i|\theta_i|>(\log\ell)/\sqrt\ell$ with negligible loss in the integral. In the remaining range the centered logarithm is its quadratic covariance term plus $O_m(\ell\max_i|\theta_i|^3)$. Rescaling by $\sqrt\ell$ gives the standard Gaussian density uniformly when each count differs from $\ell$ by at most $\sqrt\ell$. The limiting lower and upper constants depend only on $m$. Conditioning on one selected prime and summing its $\log p$ weight now bounds the expectation of $\log A$ times the central-count indicator by $`C'_m\ell^{-m/2}\log z`$, using $\sum_{p\le z}(\log p)/p\ll\log z$. Markov's inequality discards less than half the central probability for $A>N^\delta$ on choosing $\eta$ sufficiently small depending only on $m$. This choice is independent of the later scale array.

To transfer the count to the progression, fix a selected squarefree $A\le N^\delta$ and its row assignments. Prescribe the exact valuations modulo $A^2$, and sieve away all remaining root residues at primes up to $z$. The lower-bound fundamental lemma, with level $N^{1/3}$, gives at least a fixed positive multiple of the independent product as main term, in units of $N/M$. Its dimension is at most $2m$, since there are at most $2m$ roots and the small primes have already been fixed. Choose $\eta$ small enough in terms of $m$ also for this use of the lemma. Uniformity follows from the bound $\prod_{w<p\le v}(1-2m/p)^{-1}\ll_m(\log v/\log w)^{2m}$ away from the fixed small primes. The summed remainder, in count units, is $N^{1/3+2\delta+o(1)}$: the selected classes modulo $A^2$ cost at most $A(2m)^{\omega(A)}$ including assignments. The sieve divisor $l$ has at most $(2m)^{\omega(l)}$ root classes. Counting one class on the progression costs $O(1)$ beyond its main term. The same bound follows with any fixed extra exponential in $\omega(A)$ or $\omega(l)$. Distinct selected patterns are disjoint. This proves the witness lower bound. [Koukoulopoulos, fundamental lemma, Theorem 19.1](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf)

## Overlaps between different exponent vectors

For two retained vectors with exactly $j$ common deficits use the union of their distinct quadratic shifts; it has $r=2m-j$ rows. The simultaneous witness count is
```math
 \ll (N/M)\ell^{-r/2}+N^{1/3+2\delta+o(1)} .
```
For an upper bound retain only the exact numbers of distinct prime divisors at most $z$ and the fact that their combined product is at most $N^{2\delta}$. For each selected prime prescribe modulo $p$ the subset of rows in which it divides the value. Allow multiple rows when their root sets overlap, using the actual number of residues giving that subset. Sieve away all other primes up to $z$ by the upper-bound fundamental lemma, now of dimension at most $4m$. The summed error is at most $N^{1/3+2\delta+o(1)}$, since only classes modulo $A$ are needed and there are at most a fixed exponential in $\omega(A)$ possibilities. Take $\eta$ sufficiently small for this dimension too. Dropping the product bound after taking the sieve main term bounds it by a constant times the unrestricted independent probability of the required count vector.

Outside the primes dividing $2M$, the union's discriminants or differences, the categorical no-row probability is at least $1/2$ and the row probabilities are $\rho_i(p)/p$. The exceptional primes outside $M$ cost at most $O_m(\log(2\ell))$ in reciprocal sum, even for the union, since the nonzero integers whose prime divisors occur have size at most $(\log N)^{O_m(1)}$. Each clean row therefore still has mean $\ell+O(\log(2\ell))$. The modulus bound in the Fourier argument gives a maximum point probability $O_m(\ell^{-r/2})$ using just the clean primes. The remaining independent factors have modulus at most one. This proves the overlap estimate.

Let $Z(x)$ count all retained vectors witnessed by $x$. There are $\gg\ell^{m/2}$ retained vectors. There are $O(\ell^{(2m-j)/2})$ ordered pairs with exactly $j$ shared deficits, because their radix expansions force agreement on at least the $j$ corresponding coordinates. The first and second moment estimates consequently give $\sum_x Z(x)\gg N/M$ and $\sum_x Z(x)^2\ll N/M$. Cauchy–Schwarz yields $\gg N/M$ distinct $x$ with a witness.

## The actual edges

At any such $x$ choose one witness. Divide $B_i(x)$ by its $k_i$ selected primes. The remaining integer has all prime factors greater than $N^\eta$ and size at most $5N^2$, so its divisor count $t_i$ is at most $T$. The exact first powers give $\tau(B_i(x))=2^{k_i}t_i$. Use one column of the fixed array for all rows and set $u=eU_j$. Give row $i$ label $u^2(x^2-D_i)$, including root label $(ux)^2$. By coprimality and the scale identities its divisor count is
```math
 \tau(g_i U_j^2)\tau(e^2)\,(e^2 z_i)\,2^{k_i}t_i
 =u^2 d_i2^{k_i}=u^2(D_i-D_{p(i)}).
```
Thus every child maps to its parent. Distinct deficits give distinct labels. All $ux$ have the required parity and each root has only a fixed number of possible preimages $x$ across both arrays. Taking $N=Y/(2\max u)$ with the maximum over both versions proves the stated lower proportion. Since $s\asymp N$ and $k_i=\ell+O(\sqrt\ell)$, the asserted edge lengths follow.

For fixed depth these ancestors still lie within $(\log s)^{\log2+o(1)}$ of the square. The distance to the preceding square is $2s-1$. This positive-proportion result leaves unresolved whether a trajectory coming from below that preceding square reaches the tree, or whether two prescribed trajectories meet. [Old-arrival condition](terminal-square-residues.md)
