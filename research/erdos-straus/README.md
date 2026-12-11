# Erdős–Straus conjecture

## Status

**Open; no proof or disproof is claimed here.** This entry documents a prior-art audit and the exact remaining gap. The conjecture is substantially known and widely studied; no priority claim is made for this note.

For every integer $n\ge 2$, there should exist positive integers $x,y,z$ such that

```math
\frac4n=\frac1x+\frac1y+\frac1z.
```

The statement is attributed to Paul Erdős and Ernst G. Straus. Bloom and Elsholtz report that it appeared in Erdős’s 1950 paper, attributed to Erdős and Straus, and that an earlier 1950 paper of Obláth (submitted in 1948) also attributes it to Erdős.

## Verified prior art

- Bloom and Elsholtz, *Egyptian fractions* (NAW 2022), defines the conjecture, records verification through $10^{17}$, describes elementary congruence families, and states the six residual square classes modulo $840$: $1,49,121,169,289,361$. It also gives an exact equivalence between the conjecture and covering all primes by two parametrized families of congruence classes.
- Vaughan, *On a problem of Erdős, Straus and Schinzel* (Mathematika 17, 1970), proves an exceptional-set estimate of the form $`E(N)\ll N\exp\bigl(-c(\log N)^{2/3}\bigr)`$ for some absolute $c>0$. This proves density one, not the pointwise conjecture.
- Ventas, *Erdős–Straus Conjecture: Modular Inversion in Mordell Classes* (arXiv:2610.41027, 2026), proves exact finite-cutoff inversion symmetry among the six Mordell classes. Its abstract and conclusion explicitly state that this does not establish universal Grid coverage or reduce the six prime-coverage problems to four.

## Current reduction

It is enough to solve the conjecture for primes, because a representation for a divisor lifts by multiplying the three denominators. Standard identities settle all but the six Mordell classes modulo $840$; the unresolved task is pointwise coverage of primes in those classes. The Bloom–Elsholtz equivalence gives the target in a precise form: every prime must lie in at least one of the two parametrized congruence families.

The density-one theorem and fixed-cutoff inversion symmetry do not supply the missing uniform covering theorem. In particular, an inverse representative may be composite, and finite pattern symmetry is not a prime-to-prime bijection.

## Explicit non-result

A tempting route is to pair residual prime classes under modular inversion and infer that coverage in one class transfers to the other. Ventas’s Theorem 3.1 only preserves strict Grid hits up to a fixed cutoff for invertible residues; it does not prove that either member of a pair has a hit, and it does not give uniformity as the cutoff grows with the prime. This route is therefore rejected as a proof.

## Next proof target

Prove a pointwise covering lemma for the six residual prime classes, or produce a counterexample. Any future claim must check: (i) all quantifiers in the prime reduction, (ii) positivity and integrality of every Egyptian-fraction denominator, (iii) first-hit versus inherited representations, (iv) uniformity in the modulus/cutoff, and (v) the distinction between finite verification, density-one estimates, and an all-$`n`$ theorem.

## Sources

- [Bloom–Elsholtz, *Egyptian fractions* (2022), pp. 239–240](https://www.math.tugraz.at/~elsholtz/WWW/papers/bloom-elsholtz-naw5-2022-23-4-237.pdf#page=3)
- [Vaughan, *On a problem of Erdős, Straus and Schinzel* (1970)](https://doi.org/10.1112/S0025579300002886)
- [Erdős Problems, Problem 242](https://www.erdosproblems.com/history/242)
- [Ventas, *Modular Inversion in Mordell Classes* (arXiv:2610.41027)](https://arxiv.cnoctave.top/pdf/2610.41027#page=3)

This is a research record, not a solved-result claim.
