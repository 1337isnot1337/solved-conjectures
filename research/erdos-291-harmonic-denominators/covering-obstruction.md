# Why counting bad digits does not prove infinitude

The leading-digit argument for Erdős 291 leaves a question about the locations of the nonterminal roots of the harmonic sums. The following construction identifies a limit of that argument. It uses auxiliary integers in place of harmonic numerators. Its conclusion concerns the proof method alone.

**Proposition.** There are positive integers $v_j$ with $\log v_j=O(\log(2j))$ having the following properties. For each odd prime $p$ define
```math
C_p=\{1\le j\lt p:p\mid v_j\}.
```
Every $C_p$ contains $p-1$ and at most two further digits. Those further digits, when present, are a reflection pair $d,p-1-d$. Only $O(Y^{1/3})$ primes up to $Y$ have any further digits. Nevertheless every sufficiently large integer has a leading digit in $C_p$ for some prime $p$ between its square root and itself. In fact that prime has size comparable to the three-quarter power of the integer.

**Proof.** For each sufficiently large integer $d$, split $[d^4,(d+1)^4]$ into ten consecutive closed intervals with disjoint interiors and equal lengths. For each such interval $[a,b]$, we need an unused prime in
```math
\frac{b}{d+1}\lt p\le\frac{a}{d}.
```
Any such prime gives $dp\le a\le b\lt (d+1)p$. Its interval of choices has length
```math
\frac{a-d(b-a)}{d(d+1)}=(3/5+O(1/d))d^2
```
and lies at $d^3+O(d^2)$. The short-interval theorem of Baker, Harman and Pintz supplies arbitrarily many distinct primes in each interval as $d$ tends to infinity. Indeed it contains a growing number of disjoint intervals of length comparable to $(d^3)^{0.525}$ that each contain a prime. A prime in the interval can only have been used at an earlier index $e$ satisfying $e=d+O(1)$, since $p=e^3+O(e^2)=d^3+O(d^2)$. Only boundedly many primes are therefore ineligible. Choose one new prime and assign it digit $d$. [Baker, Harman and Pintz, Theorem 1](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=1)

Give every odd prime its final digit. Give each assigned prime its designated digit and its reflection as well. Define $v_j$ as the product of the primes given digit $j$, using the empty product one. At most ten primes have designated digit $j$, all $O(j^3)$. For a reflected occurrence, $j=p-1-d=d^3+O(d^2)$ forces $d=j^{1/3}+O(1)$, and each such $d$ allows only the one prime $p=j+1+d$. The final digit contributes at most $j+1$. This proves the height bound and the stated description of $C_p$. Counting at most ten assigned primes per $d$ gives $O(Y^{1/3})$ assigned primes up to $Y$.

For any sufficiently large integer $n$, its cell gives $dp\le n\lt (d+1)p$ with $1\le d\lt p$ and $p\asymp n^{3/4}$. Its leading digit in base $p$ is $d$. This proves the covering assertion.

In this construction the single-prime weights of the assigned digits alone sum to the order of $\log\log Y$ through $p\le Y$. Each of the ten primes assigned at $d$ contributes $\log(1+1/d)/\log p\asymp1/(d\log d)$. Thus even this slow divergence, boundedly many prime factors per digit, a much smaller height than that of harmonic numerators, and the reflection identity together permit a covering of the entire tail. An argument proceeding from these estimates needs additional information about which primes divide the actual harmonic numerators.
