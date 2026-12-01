# Descent from primes of multiplicity at least three

**Partial theorem for Erdős #364.** Fix a squarefree $d>1$ with an even fundamental Pell coordinate $T_1$, and write $T_j$ for the rational part of the $`j`$th power of its fundamental norm-one integer Pell unit $\epsilon$. To test powerful terms at odd indices greater than one, it suffices to test divisors of a single effectively constructed integer **if** a finite complete list of the possible terminal primes described below is available. No finiteness assumption is needed for the descent from the terminal primes of an individual term.

For an odd prime $q$ dividing an odd-index term, let $\alpha(q)$ be the first index with $q\mid T_{\alpha(q)}$. Call $q$ exceptional here if $\alpha(q)>1$ is odd and $q^3\mid T_{\alpha(q)}$. The cube in this definition is essential. The usual primitive-divisor obstruction uses divisibility by the square. [Yüksel Sayim, Part I, Corollary I.4.8](https://doi.org/10.5281/zenodo.23127702)

## Order and squarefree-part facts

Such a prime $q$ is coprime to $2d$. Reduction in the norm-one group over $\mathbb F_q$ gives order $4\alpha(q)$ for $\epsilon$ and

```math
4\alpha(q)\mid q-\left(\frac d q\right),\qquad
q\mid T_j\quad\Longleftrightarrow\quad j/\alpha(q)\text{ is an odd integer}.
```

The split group has order $q-1$ and the nonsplit group has order $q+1$. The equivalence follows from $q\mid T_j$ exactly when $\epsilon^{2j}=-1$ after reduction. In particular every prime factor of $\alpha(q)$ is strictly smaller than $q$. For odd $u$ with $q\nmid u$, we also have $v_q(T_{u\alpha(q)})=v_q(T_{\alpha(q)})$: the Chebyshev polynomial of degree $u$ has linear coefficient $u(-1)^{(u-1)/2}$, a unit modulo $q$, and its remaining terms are multiples of the cube of its argument. See also [Part I, Lemma I.4.3](https://doi.org/10.5281/zenodo.23127702).

We use two published results on Pell squareclasses. Cohn's theorem says a square $T_j$ can occur only at $j=1,2$. If $T_j=b v^2$ with $b>1$ squarefree, the Bennett–Walsh theorem says $j$ is the first index at which $b$ divides a term. For an odd $j$ this gives

```math
j=\mathop{\mathrm{lcm}}_{q\mid b}\alpha(q).
```

Indeed all the ranks are odd divisors of $j$, and their least common multiple is the first common odd multiple; the divisibility equivalence rules out an earlier index. If $2\mid b$, put $\alpha(2)=1$, since $T_1$ is even and every odd-index term is even. [Bennett and Walsh, Theorems 1.1 and 1.2](https://personal.math.ubc.ca/~bennett/BW-PAMS.pdf)

## A bound from the terminal primes of one term

Suppose $k>1$ is odd and $T_k$ is powerful. Write $b$ for its squarefree part. It is greater than one by Cohn's theorem. Start with the set $S_k$ of odd primes $q\mid b$ with $q\nmid k$ and $\alpha(q)>1$. Each such prime is exceptional: its valuation in $T_k$ is odd and at least three, and the valuation is unchanged from $T_{\alpha(q)}$.

Given any finite set $S$ of exceptional primes, form a finite set $C(S)$ by starting with $S$ and adjoining all prime divisors of $\alpha(q)$ whenever an included odd prime $q$ has a defined odd rank. Stop at primes with no such rank. This process terminates because every new prime on a descent path is smaller than its predecessor. Set

```math
L(S)=\mathop{\mathrm{lcm}}\{\alpha(q):q\in C(S),\ \alpha(q)\text{ defined and odd}\},
```

with the empty least common multiple equal to one. Then $k\mid L(S_k)$.

To prove this, fix a prime power $\ell^e$ exactly dividing $k$. The squareclass rank identity supplies $q_1\mid b$ with $\ell^e\mid\alpha(q_1)$. In particular $q_1>\ell$ and its rank exceeds one. If $q_1\mid k$, apply the identity to $q_1$ to find a strictly larger $q_2\mid b$ with $q_1\mid\alpha(q_2)$. Continue only while the current prime divides $k$. The increasing chain must end at a prime in $S_k$, since $k$ has finitely many prime factors. Descending from that terminal prime recovers $q_1\in C(S_k)$ and hence $\ell^e\mid L(S_k)$. Do this for each prime power in $k$.

Consequently every nonfundamental powerful odd-index term forces at least one exceptional prime of rank greater than one. If a finite set $S$ contains all exceptional primes for this fixed $d$, then every such $k$ divides $L(S)$; the ranks can be computed by order reduction modulo each prime. This hypothesis is open in general. Given only a list up to a cutoff, the argument says a term outside its divisors requires an additional exceptional prime. It does not exclude that prime.

## Distinct ranks for prime powers

For every odd prime power $h=\ell^j$ dividing $k$ there is an odd prime $q_h$ whose first rank is exactly $h$ and whose valuation in $T_h$ is odd. Indeed $T_h$ is not a square. Its squarefree part first occurs at $h$ by the squareclass theorem, so some prime of that part fails to divide $T_{h/\ell}$. Its rank divides $h$ but not $h/\ell$, and it cannot be two. The resulting $q_h$ are distinct as $h$ varies. Whenever $q_h\nmid k$, powerfulness of $T_k$ forces $q_h^3\mid T_h$. Also $q_h\ge4h-1$.

In particular, if $\ell$ is the largest prime factor of $k$, every power $\ell^j\mid k$ forces a distinct exceptional prime of rank $\ell^j$, since its $q_h$ exceeds $\ell$. Across all prime powers dividing $k$ there are at least $\Omega(k)-\omega(k)+1$ distinct exceptional primes: there are $\Omega(k)$ ranks, and at most $\omega(k)-1$ witnesses can divide $k$, because no witness can be its smallest prime factor. Here $\Omega$ and $\omega$ count prime factors with and without multiplicity. This improves the required multiplicity to three at these prime-power ranks, using the squareclass theorem in addition to the standard order calculation.

For the full conjecture the discriminant can vary without bound. Even in one field a large exceptional prime can escape a bounded list, and the fundamental term $k=1$ is outside this descent.
