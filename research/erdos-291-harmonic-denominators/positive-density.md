# When does the equality set have positive logarithmic density?

Let $b_p$ denote the logarithmic weight of the true harmonic bad digits, as in the [density note](log-density.md).

**Theorem.** The set of indices with $q_n=1$ has positive logarithmic density if and only if $\sum_p b_p$ converges. No rational-independence conjecture is required.

In particular, convergence would imply the open half of Erdős 291. Divergence only implies logarithmic density zero. The proof uses a theorem on logarithms of algebraic numbers to handle rational dependencies among the prime frequencies.

## Finitely many prime frequencies in a finite-dimensional space

For a rational vector space $U\subset\mathbb R$ of finite dimension $r\ge1$, at most $r(r-1)+1$ primes satisfy $1/\log p\in U$.

To see this, take a rational basis $\alpha_1,\ldots,\alpha_r$ of $U$. For each such prime write $1/\log p=\sum_i a_{pi}\alpha_i$ with rational coefficients. The vector
```math
x_p=(a_{p1}\log p,\ldots,a_{pr}\log p)
```
has coordinates in the rational vector space $\mathcal L$ of logarithms of nonzero algebraic numbers. Its scalar product with $\alpha$ is one. Fix any one of the primes $p_0$ if the set is nonempty. All differences $x_p-x_{p_0}$ lie in $V\cap\mathcal L^r$, where $V$ is the complex hyperplane perpendicular in the bilinear sense to $\alpha$. Rational independence of the basis gives $V\cap\mathbb Q^r=0$.

Waldschmidt's Theorem 13.1 with no additive coordinates, $r$ multiplicative coordinates and the zero subspace as the auxiliary algebraic subspace gives
```math
\dim_{\mathbb Q}(V\cap\mathcal L^r)\le r(r-1).
```
The differences indexed by $p\ne p_0$ are rationally independent: in each coordinate of a rational dependence, the coefficient of $\log p$ for $p\ne p_0$ must vanish by unique factorization. At least one $a_{pi}$ is nonzero, so the coefficient of the difference indexed by $p$ vanishes. Counting the independent differences proves the bound. [Waldschmidt, *Linear independence of logarithms of algebraic numbers*, Chapter 13, Theorem 13.1 and its hyperplane formulation, PDF pp. 109–110](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/LIL.pdf#page=110)

## Conditioning on all primes in one rational span

Suppose $\sum_p b_p$ converges. Choose a finite cutoff $Y\ge3$ with $\sum_{p>Y}b_p<1/2$. Let $U$ be the rational span of $1/\log p$ for odd primes $p\le Y$. Put $`S=\{p\text{ odd prime}:1/\log p\in U\}`$. The preceding bound makes $S$ finite. Let $E$ be the event that every prime in $S$ has leading digit one. Its logarithmic probability $c$ exists and is positive. Indeed a fixed real time strictly between zero and $\log 2$ puts every phase inside its digit-one interval. A neighborhood of that point in the compact orbit closure has positive Haar measure. Finite-time initial periods do not affect the limiting probability.

For each odd prime $p$ outside $S$, the single phase $t/\log p$ is independent of the entire vector of phases indexed by $S$ in the limiting logarithmic distribution. A character involving a nonzero integer multiple of $1/\log p$ cannot have frequency zero, since that number is outside $U$. Character averaging therefore gives the product of Haar measure on the old orbit closure and uniform measure on the new circle. In particular,
```math
d_{\log}(E\cap\{n:p\mid q_n\})=c b_p .
```
Primes outside $S$ need not be jointly independent.

For a finite set of outside primes, the union bound inside $E$ costs at most $c$ times the sum of their weights. Truncate first at $Z>\max S$ and then send $Z$ to infinity. The omitted primes have total upper logarithmic density at most $\sum_{p>Z}b_p$ by the uniform first-period bound in the [density proof](log-density.md). Thus
```math
d_{\log}(G)\ge c\left(1-\sum_{p\notin S}b_p\right)>c/2 .
```
Here all prime sums may omit 2. For the converse, divergence already gives $d_{\log}(G)=0$ by the pairwise-variance argument. This proves the criterion.

The same proof applies to any choice of subsets of the true bad digits. It gives positive logarithmic density for simultaneous avoidance of every subfamily with summable weights, even after prescribing digit one at any additional finite list of prime bases. One simply includes the prescribed primes before taking their rational span. This permits an infinite family of obstructions to be removed at once. Deciding convergence for all the true bad digits, or obtaining infinitely many survivors in the divergent case, remains open.
