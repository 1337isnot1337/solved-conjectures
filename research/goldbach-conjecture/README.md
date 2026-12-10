# Goldbach's conjecture

## Scope and status

**Conjecture.** Every even integer (Nge 4) is the sum of two primes:
[
R_2(N):=sum_{substack{p+q=N\p,q {m prime}}}1>0.
]

This is the binary (strong) Goldbach conjecture. It is substantially known and remains unresolved. This note is a research checkpoint, not a proof or disproof.

The related ternary conjecture is *not* an open target: Helfgott proved it in [arXiv:1312.7748](https://arxiv.org/abs/1312.7748). A current arXiv manuscript claiming an “elementary proof” of the binary conjecture uses approximation steps such as (G(2x+2)-G(2x)\approx H(2x)-H(2x+2)) and is not treated as a resolution; the approximation is not an explicit inequality with a sign strong enough to imply (G(2x)>0). A separate 2026 manuscript is explicitly conditional. These are checked as claims, not accepted as established resolutions.

## Prior-art checkpoint

- Chen's theorem ([Chen 1973, DOI](https://doi.org/10.1360/ya1973-16-2-157)) proves that every sufficiently large even (N) is (p+P_2), where (p) is prime and (P_2) has at most two prime factors. This is the closest classical unconditional replacement of (1+1) by (1+2).
- Helfgott's theorem above settles the weak/ternary problem, but its circle-method argument does not give the binary statement.
- Oliveira e Silva, Herzog and Pardi verified the binary statement through (4\cdot 10^{18}) ([Mathematics of Computation](https://doi.org/10.1090/S0025-5718-2013-02787-1)); finite verification leaves the infinite tail untouched.
- The literature and current primary-source claims were screened for a complete binary resolution. No independently established proof or counterexample was found.

## Exact gap

Chen's sieve produces a positive count for
[
R_{1,2}(N)=sum_{N=p+P_2}1,
]
but the desired quantity is (R_2(N)). The unresolved step is to show that the (P_2) contribution contains at least one genuine prime complement for every even (N). A valid improvement must retain a pointwise statement for each (N), not merely an average over (N) or a finite computation.

The standard parity obstruction is relevant: sieve inequalities can control almost-primes while failing to distinguish numbers with one prime factor from numbers with two. This explains why Chen's theorem does not immediately iterate to (1+1); it is an obstruction to a proof strategy, not a disproof of Goldbach.

## Current research direction

Try to prove an explicit lower bound for a weighted binary correlation that dominates the (P_2)-contamination:
[
sum_{p+q=N} w(p,q)
;>;
sum_{substack{p+ab=N\a,b {m prime}}} w'(p,a,b)
]
with nonnegative weights and a pointwise error bound uniform in every even (N). Any such inequality would imply (R_2(N)>0). No such bound has been established here.

**Conclusion:** named conjecture selected; prior-art screen completed; no resolution claimed; the exact missing inequality and next proof target are recorded.
