# Counterexample to the claimed support restriction

**Prior-claim audit.** The known five-divisor Pell family contradicts the intermediate support restriction in Theorem 3.34 of [Koch's manuscript](https://doi.org/10.5281/zenodo.20651083), in addition to its advertised bound of four. This identifies an arithmetic failure before the manuscript's final obstruction. It does not address the existence of some absolute divisor bound.

Theorem 3.34 uses the prime-level factorization with atoms $x_S$, where $S\subseteq V$ and $V$ is the set of five upper divisors. It asserts that for all sufficiently large active examples with bounded directed quotient gaps, the smaller of
```math
C_3=\prod_{S\notin \{\varnothing\}\cup\{S:|S|=3\}}x_S,
\qquad
C_2=\prod_{S\notin \{V\}\cup\{S:|S|=2\}}x_S
```
is bounded for fixed window coefficient. The statements below use the paper's prime-level atoms, formed by putting level $\ell$ of prime $p$ into the atom for the indices whose upper divisors are divisible by $p^\ell$.

## The Pell family enters the stated chamber

Take the [five-divisor family of m-czech](https://www.erdosproblems.com/forum/thread/887#post-7374), with
```math
n=(x^2-1)(x^2-4)(x^2-16)(x^2-49),
\qquad z^2-56x^2=65.
```
The positive orbit starting at $(x,z)=(37,277)$ and iterating $(15x+2z,112x+15z)$ has $x\to\infty$. Take the five upper divisors in the source, namely the three pair products of $x^2-1,x^2-4,x^2-16$, then $(x+7)(x-4)(x-2)(x-1)$ and $x^4-35x^2+56+2xz$. The source proves they are in the fourth-root window with $C=31$. The Pell identity for the fifth factor pair, the distinct pair sums and the strict window inequalities can also be verified directly.

Sort the divisors in increasing order. For every pair, the [four-cell factorization](prime-factor-rank.md) writes the reduced directed quotients as $a<b$ and yields
```math
0\lt (g-h)(b-a)=(d_j+e_j)-(d_i+e_i)\lt C^2.
```
Thus $1\le b-a\lt C^2$ at every edge and both directed quotients grow as $n^{1/4}$. There is neither a bounded directed quotient nor an unbounded directed gap along this orbit. The uniform bound $C^2$ on the gap follows directly from the fixed-window hypotheses for every witness to which the clipping statement is applied.

## Both products outside the proposed supports grow

Put $A=x^2-1$, $B=x^2-4$, $D=x^2-16$ and $E=x^2-49$. The gcd of the five upper divisors divides $\gcd(AB,AD,BD)$, which divides $\gcd(A,B)\gcd(A,D)\gcd(B,D)$. The last divisibility follows by ordering the three prime exponents and taking the sum of the two smallest on the left. The product of the three gcds is at most $3\cdot15\cdot12=540$.

The gcd of the complements of the first three chosen divisors is $E\gcd(A,B,D)$, with $\gcd(A,B,D)\le 3$. The complement of the fourth is $(x-7)(x+4)(x+2)(x+1)$. Consequently the gcd of all five complements is at most
```math
3(x-7)\gcd(x+7,(x+4)(x+2)(x+1))\le270(x-7).
```
In the prime-level atoms, $x_V$ is the gcd of the upper divisors and $x_\varnothing$ is the gcd of their complements. Thus $\log x_V=O(1)$ and $\log x_\varnothing\le \tfrac18\log n+O(1)$, since $n\asymp x^8$.

Let $L=\log n$. Each upper divisor is comparable to $\sqrt n$, so
```math
\sum_{S\subseteq V}|S|\log x_S=\sum_{i\in V}\log d_i
=\tfrac52L+O(1).
```
On the proposed $C_3$ support, the only negative contribution to $\sum_S(3-|S|)\log x_S$ would come from outside the support. Equivalently,
```math
\tfrac12L+O(1)
=3\log x_\varnothing
 +\sum_{S\notin\{\varnothing\}\cup\{S:|S|=3\}}(3-|S|)\log x_S
\le 3\log x_\varnothing+2\log C_3.
```
It follows that $\log C_3\ge\tfrac1{16}L-O(1)$. Complementing every pattern exchanges $C_3$ with $C_2$ and $x_\varnothing$ with $x_V$. The complementary first moment is also $\tfrac52L+O(1)$, so $\log C_2\ge\tfrac14 L-O(1)$. In particular $\min(C_3,C_2)\gg n^{1/16}$ on this orbit.

This refutes the stated bounded-support conclusion on actual integer divisors. A replacement argument must allow growth away from both proposed supports even when every quotient is active and every directed quotient gap stays bounded.
