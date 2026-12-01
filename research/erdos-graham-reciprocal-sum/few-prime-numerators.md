# A counterexample needs at least four primes in its reduced numerators

Erdős worker 15, December 1, 2026. Partial theorem on [Erdős problem 243](https://www.erdosproblems.com/243). This concerns primes in the **numerators of reduced rational tails**. Bado's [prime-support estimate](https://doi.org/10.13140/RG.2.2.36612.08325) concerns the selected denominators.

**Theorem.** Under the original rational-sum and limiting-growth hypotheses, if all sufficiently late reduced tail numerators have their prime factors in one fixed set of at most three primes, the sequence is eventually Sylvester. For four fixed primes, any counterexample has arbitrarily long intervals on which the prime supports of the reduced numerators alternate between two complementary pairs, the clearing gcd stays constant, and both prime-power factors of each numerator exceed any prescribed bound.

## Gaps between prime powers

Use the [integer tail recurrences](turning-heights.md) and let

```math
 G_n=\gcd(C_n,D_n)=\gcd(C_n,C_{n+1}),\quad
 u_n=C_n/G_n,\quad h_n=G_{n+1}/G_n.
```

Here $G_n$ divides both $C_{n+1}$ and $D_{n+1}$, so $h_n$ is a positive integer. Consecutive $u_n$ are coprime, because $u_n$ and $C_{n+1}/G_n$ are coprime. The growth hypothesis gives $C_{n+1}/C_n\to1$. Indeed, writing $R_n$ for the reciprocal tail, we have $a_n R_n\to1$ since $a_{n+1}\sim a_n^2$ and the later terms grow at least geometrically. Thus $a_n R_{n+1}/R_n\sim a_n^2/a_{n+1}\to1$. This is the usual [Koizumi tail estimate](https://math.colgate.edu/~integers/aa28/aa28.pdf). The two bounds we use are

```math
 \frac{u_{n+1}}{u_n}=\frac{C_{n+1}}{h_n C_n}\le \frac{C_{n+1}}{C_n},
 \qquad
 \frac{|h_n u_{n+1}-u_n|}{u_n}\longrightarrow 0.
```

On a non-Sylvester orbit $u_n\to\infty$. Otherwise the second bound forces $h_nu_{n+1}=u_n$ at some arbitrarily late index, equivalently $C_{n+1}=C_n$. Then $C_n\mid D_n$ and $C_{n+1}\mid D_{n+1}$. Once the consecutive cleared ratios stay strictly between one half and three halves, the next ratio must be an integer and therefore equals one. Iterating gives constant cleared numerator and the Sylvester tail.

Fix a finite set of primes $S$ and a bound $B\ge2$. Call a positive $S$-supported integer exceptional if at most one of its exact prime-power factors exceeds $B$. The exceptional integers lie in a finite union of sets of the form $t p^k$, since the product of all the other prime-power factors is at most $B^{|S|}$. Include the integer one separately. Any such union contains a bounded number of points in $[X,3X/2]$, uniformly in $X$: each geometric progression with ratio at least two meets the interval at most once. Consequently this interval has a subinterval $(a,b)$ containing no exceptional integer, with $b/a\ge1+c$ for a constant $c>0$ depending only on $S,B$.

Suppose $u_n\to\infty$. Take the first index $j$ with $u_j\ge b$ and the last preceding index $i$ with $u_i\le a$. Between these two indices every $u_n$ belongs to $(a,b)$. As $X\to\infty$ these crossing indices tend to infinity. Write $1+\eta$ for an upper bound on all the consecutive cleared ratios from $i$ onwards, chosen with $\eta\to0$. Then

```math
 1+c\le b/a\le(1+\eta)^{j-i}.
```

Hence the intervening intervals of indices are arbitrarily long. At every step entirely within one such interval, $h_n=(C_{n+1}/C_n)(u_n/u_{n+1})\le(1+\eta)(3/2)<2$ eventually, so $h_n=1$. This argument permits downward jumps of the reduced numerators outside the interval.

If the eventual prime support is contained in $S$, each intervening numerator has at least two distinct prime-power factors exceeding $B$. Consecutive numerators are coprime. Two consecutive such integers already require four distinct primes. If $S$ has exactly four members, each numerator therefore uses exactly two and its neighbour uses the complementary two. This proves the theorem. The [four-prime local construction](coherent-local-profile.md) shows why excluding every four-prime profile would require additional information.

## An arithmetic test for four primes

For disjoint pairs $P,Q$ of primes call the direction from $Q$ to $P$ admissible when there exists a squarefree product $b$ of a subset of $Q$, possibly the empty product, for which $-b$ is a unit square at **both** members of $P$: test modulo the prime when it is odd, and modulo eight when it is two. A four-prime counterexample needs a partition into two pairs admissible in both directions.

Indeed among arbitrarily long intervals from the theorem, choose a repeated partition. On any such interval with constant clearing gcd, divide the recurrence by this gcd. At an interior height supported on $P$, its two neighbouring heights $U,W$ are supported on $Q$. The multiplier immediately before the middle height satisfies $Ux^2+W\equiv0$ modulo that height. The square class of $W/U$ is represented by a single squarefree product $b$ of primes from $Q$, the same $b$ at both primes in $P$. If two belongs to the middle support, choose the prime-power bound at least four, so the middle height is divisible by eight. Odd squares are one modulo eight, hence the same witness test also holds there. This proves admissibility. The other direction follows at the next height.

Conversely, any four primes that pass this partition test admit a single diverging, locally realizable alternating-support profile with successive ratios tending to one. To construct it, fix a witness product in each pair for the test at the opposite pair. On successive visits to one pair, alternate the parity vector of the two exponents between the zero vector and the indicator vector of its witness product. Require positive exponents throughout, and require any exponent of two to be at least three. The ratio of successive heights on that side then has precisely the chosen square class. Do the same on the other side. Each prescribed parity class of exponents has multiplicative gaps tending to one, by the two-logarithm argument in the [profile construction](coherent-local-profile.md): changing parity just multiplies the set of positive even powers by a fixed constant, after allowing the corresponding minimum positive exponents.

Choose $U_k$ in its prescribed parity class just above $k$, and $V_k$ in its prescribed opposite-pair class just above $\max(U_k,U_{k+1})$. Then $U_k,V_k\sim k$ and every turn is strict. At each odd prime power of an internal height, $-W/U$ is a unit square: the witness supplies a root modulo the odd prime, and each of its two simple roots lifts to every power. The difference formula in the [finite-word lemma](coherent-local-profile.md) therefore applies. At two the branch count differs, as proved below. The local conditions are independent, with the terminal absorption condition $q(H_L)\mid x_{L-1}$ from the [two-height proof](alternating-heights.md). Thus every sufficiently late finite prefix is realized and can be completed to a rational Sylvester tail. All its internal reduced heights equal its prescribed cleared heights because consecutive prescribed heights are coprime. A profinite seed realizes the entire profile. This proves sufficiency for **local realizability**; a counterexample requires an ordinary integer seed.

If no partition passes, the original full growth hypothesis therefore forces a Sylvester tail on that four-prime support. For example, the primes 3, 5, 11, 19 fail all three partitions. Each direction has only four possible witness products, so this particular exclusion uses just Euler's criterion modulo the four primes. For the partition with 3 and 5 together, none of 1, 3, 5, 15 works modulo 11. When 3 and 19 are together, none of 1, 5, 11, 55 works modulo 19. For the remaining partition, products of 3 and 11 allowed at 5 are 1 and 11, while those allowed at 19 are 3 and 33. The two lists are disjoint.

## The division at two

Write $U,H,W$ for successive heights in the constructed word and $F(x)=(Ux^2+W)/H-x$. If $H$ is odd and $U$ is even, $F(x)-F(z)$ has exactly the valuation of $x-z$ at two, since $U(x+z)-H$ is odd. The map permutes residues at each precision.

If $2^e$ exactly divides $H$, with $e\ge3$, both $U,W$ are odd. The admissibility test gives $-W/U=1$ modulo eight. Any odd residue equal to one modulo eight has exactly four square roots modulo $2^e$. For completeness, at $e=3$ they are all four odd classes. At each subsequent lift, roots paired by adding $2^{e-1}$ have squares differing by $2^e$ modulo $2^{e+1}$, so one of each pair lifts in both ways. The four roots modulo $2^e$ form two classes modulo $2^{e-1}$, each with its two refinements. Those two coarser classes have distinct residues modulo four: negation interchanges them because an odd residue and its negative differ modulo four.

On either coarser class take distinct inputs $x,z$. Both are congruent modulo four, so $x+z$ equals two modulo four. The integer $U(x+z)-H$ has valuation exactly one at two. It follows that

```math
 v_2(F(x)-F(z))=v_2(x-z)-(e-1).
```

The quotient is integral at two on the entire class. Its refinements modulo $2^{k+e-1}$ therefore map bijectively onto all residues modulo $2^k$. The surviving fraction at this step is $4/2^e$, with uniform output at every finite precision. This gives the inverse branches needed for compatible prefixes and terminal absorption, including arbitrarily large powers of two. It completes the local classification for four fixed primes without a parity restriction on the support.
