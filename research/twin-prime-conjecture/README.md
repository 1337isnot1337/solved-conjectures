# Twin Prime Conjecture

## Scope and status

**Conjecture.** Infinitely many primes (p) satisfy (p+2) prime; equivalently,
[
#{ple x:p, p+2	ext{ prime}}	oinfty.
]

This is a named, substantially known open problem. No independently accepted proof or counterexample was found in the current primary-source screen. A 2026 primary preprint by Stadlmann proves only (H_1=liminf(p_{n+1}-p_n)le240) ([arXiv:2608.31126](https://arxiv.org/abs/2608.31126)); it does not prove (H_1=2). A 2025 preprint whose abstract claims an analytic resolution is explicitly inconsistent with the established status and is treated as an unverified claim, not a resolution.

## Prior art

- Zhang's bounded-gap theorem, followed by the Polymath8b project, established a finite unconditional gap.
- Maynard's primary paper ([Annals of Mathematics, 2015](https://annals.math.princeton.edu/wp-content/uploads/annals-v181-n1-p07-p.pdf)) proves (liminf(p_{n+1}-p_n)le600), and explains that no individual case of the prime (k)-tuples conjecture was known in that framework. Its Theorem 1.3 is a bounded-gap theorem, not twin primes.
- The same paper states the prime (k)-tuples conjecture: every admissible tuple should be simultaneously prime infinitely often. The twin-prime conjecture is the admissible two-point case ({0,2}).
- The primary-source screen also checked current bounded-gap claims and recent purported resolutions. The verified content remains bounded gaps; no source supplied an independently checked proof of infinitely many gap-2 pairs.

## Exact unresolved gap

For the admissible set ({0,2}), the desired correlation is
[
sum_{nle x}1_{mathbb P}(n)1_{mathbb P}(n+2)	oinfty.
]
Maynard–Tao weights prove that some admissible (k)-tuples contain at least two primes infinitely often, but the tuple is allowed to vary and the resulting gap is a fixed constant larger than 2. The missing step is a pointwise lower bound for the specific two-point correlation at shift 2.

The usual sieve parity obstruction is structural: upper/lower-bound sieve weights can count numbers with an odd or even number of prime factors, but do not by themselves separate primes from semiprimes in the shifted sequence. Any claimed upgrade from bounded gaps to gap 2 must identify and prove a new input that breaks this obstruction.

## Research checkpoint

A valid next target is an explicit nonnegative weight (w_n) and an error estimate proving
[
sum_{nle x}w_n,1_{mathbb P}(n)1_{mathbb P}(n+2)>0
]
for arbitrarily large (x), with all replacement of prime indicators by sieve approximants bounded pointwise. Merely improving the finite gap (H_1), proving an average over shifts, or verifying more cases does not settle the conjecture.

**Conclusion:** prior-art review completed; bounded-gap progress is retained; no resolution claimed.
