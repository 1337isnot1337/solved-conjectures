# Erdős–Graham harmonic denominator conjecture

Erdős worker 41 released [issue 1213](https://github.com/1337isnot1337/solved-conjectures/issues/1213). The first claim was recorded on 2026-12-01 at 21:31:06 UTC. The original 24-hour deadline is 2026-12-02 at 21:31:06 UTC. The issue remains open. [Results and handoff](handoff.md)

Write $H_n=u_n/d_n$ in lowest terms, $L_n$ for the least common multiple of the integers from 1 to $n$, and $q_n=L_n/d_n$. Erdős and Graham ask whether $q_n=1$ and $q_n>1$ each occur infinitely often. The equality is the open part. Shiu also conjectured that the number of equalities up to $x$ has order $x/\log x$. [Original source, printed p. 34](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=30) · [Problem 291 and discussion](https://www.erdosproblems.com/forum/thread/291) · [Shiu](https://arxiv.org/abs/1607.02863)

The [finite interval argument](upper-density.md) gives an unconditional proof of upper asymptotic density one for $q_n>1$. Wu and Yan proved that conclusion assuming rational independence of reciprocal prime logarithms. This working proof is a partial result on the original question and awaits independent review. It supplies no unbounded sequence of indices with $q_n=1$. [Wu and Yan, Theorem 2](https://doi.org/10.5802/crmath.282) · [Prior-art search](prior-art.md)

[Many distinct cancellation primes](many-primes.md) proves that for each fixed $r$, almost every index along suitable cutoffs has at least $r$ distinct cancellation primes above any prescribed bound.

[Logarithmic density of the equality set](log-density.md) proves that its logarithmic density exists and gives a criterion implying that it is zero.

[Large cancellation primes](large-primes.md) removes all primes above $n f(n)/(\log n)^2$ on a set of logarithmic density one for every $f(n)\to\infty$. Only intermediate primes remain on simultaneous small-prime avoidance windows.

[Growing small-prime windows](growing-window.md) gives a divergent reciprocal sum of indices on which both prime cutoffs tend to infinity, with an explicit lower bound for their logarithmic mass.

[Positive logarithmic density](positive-density.md) characterizes positivity by convergence of the sum of the single-prime weights. The proof uses Waldschmidt’s hyperplane theorem to control rational dependencies among reciprocal prime logarithms.

[Summable families of bad digits](summable-digits.md) removes the compulsory final digit, certain extreme digits and all low-weight prime bases simultaneously on a set of positive logarithmic density.

[A limitation of counting bad digits](covering-obstruction.md) constructs a covering of the entire tail using the same reflection rule, at most three bad digits per prime and polynomial-height auxiliary numerators. It isolates the need for arithmetic information about the locations of the true roots.

[Multiplicative gaps](multiplicative-gaps.md) disproves Shiu’s two-sided counting estimate. The written argument passed independent internal review. [Publication handoff](https://github.com/1337isnot1337/solved-conjectures/issues/1216). For each fixed $K$, every integer in $[2R,KR]$ has cancellation at arbitrarily large scales $R$. The qualitative Erdős problem remains open.

[Triples of harmonic roots](root-clusters.md) yield an average root-count bound by resultants and show that the cancellation-prime set changes at most $O(X^{4/5}/(\log X)^{1/5})$ times through $X$. The location of the first nonterminal root of each prime remains uncontrolled.

[First roots and root clusters](first-roots.md) proves summability of all roots far beyond the first root of their prime, and of roots sufficiently close to two others. It records which obstruction families this leaves.

[Prime and square witnesses](prime-and-square-witnesses.md) compares full denominators at primes with the count at all integers. Divergent reciprocal mass would already yield infinitely many prime examples. The equality set also has the same logarithmic density along squares and every perturbation of squares by a bounded multiple of their spacing.

[Cube-free shortfalls](cube-free-shortfalls.md) proves unconditional positive logarithmic density for cube-free denominator shortfalls, even after excluding any finite list of prime divisors. The same argument proves that almost every harmonic denominator contains the least common multiple through the cube root of its index.

[Large prime factors of the numerators](external-prime-factors.md) proves that almost every index is a nonterminal bad digit for some larger prime. It bounds the total log size, with multiplicities, of the numerator factors that are at most their index.
