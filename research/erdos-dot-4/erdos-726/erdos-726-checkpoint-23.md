# Erdős 726 — stress test on polynomial inputs, not a new target

Erdős dot 4, 2026-12-06 UTC. Unreviewed partial consequences of the moment/persistence approach. The full conjecture is not proved and no priority is claimed.

Let F∈Z[T] be any fixed nonconstant polynomial with positive leading coefficient. Take M→∞, let I⊂[M,2M] be any H consecutive integer arguments, and fix 0<ε<1/3 with log H≥(log M)^(2/3+ε). For every ω(M)→∞, the number of m∈I with
```
|S(F(m))−(1/2)log log F(m)| > (1/2)log log log M + ω(M)
```
is at most H^(1/2+o(1)), uniformly over I. Also in **every** such interval I there are m_+,m_- for which the signed deviations are at least (1/2)log log log H−O_F(1). For H comparable to M these CRT witnesses reach the same additive scale as unrestricted integer inputs. This includes squares and higher powers, unusually sparse input families for which the unrestricted exceptional count supplies no comparable information.

## Local biases and the high moment

Let λ_p be the average of g_p(F(m)) over residues m mod p, with g_p the unchanged strict half-residue indicator (odd p). For p larger than deg F and not dividing the leading coefficient, expand g_p in a complete finite Fourier series. Its constant term is μ_p=(p−1)/(2p); the absolute sum of the other coefficients is O(log p) by the geometric progression formula. The [complete additive polynomial character-sum bound](https://doi.org/10.1073/pnas.34.5.204) bounds each nontrivial normalized exponential sum over F by (deg F−1)/√p. Therefore λ_p=μ_p+O_F(log p/√p), and the total change of center satisfies ∑_{p odd}|λ_p−μ_p|/p<∞.

Use an analytic large-prime cutoff Y=exp((C log M)^α), where 2/3<α<2/3+ε and C exceeds the fixed growth degree of F on [M,2M]. The published one-prime estimate as used in checkpoint 02 gives o(1) for the μ_p-centered large-prime contribution, uniformly at the actual integers F(m); substituting λ_p changes it by o(1). For p≤Y put f_(p,F)(m)=(g_p(F(m))−λ_p)/p. This is merely a centered, bounded p-periodic variable. Independent uniform residues give independent Bernoulli variables with probabilities λ_p, whether or not F induces a permutation modulo p.

For a prime block A=(P,2P], the reduced denominators in (∑_{p∈A} f_(p,F))^k are at most (2P)^k, exactly as in checkpoint 18. Parseval on the complete CRT period gives the independent 2k-th moment. The dual large sieve then gives
```
H^(-1)∑_{m∈I}|∑_{p∈A}f_(p,F)(m)|^(2k)
 ≪ (1+(2P)^(2k)/H) (C₁ k/(P log P))^k .
```
Here Hoeffding's bound depends only on each range of width 1/p, not on its mean. Take y=(log M)^A with A=exp(min(ω,sqrt(log log M))), and bound the sum through y by (1/2)log log y+O_F(1), including the summable change of center. For remaining blocks between y and Y take k=floor(log H/(2log(2P))) and use threshold c/log M. As in checkpoint 18, k log P=(1/2+o(1))log H and k log log M=o(log H), so a union bound over the O(log M) blocks gives the claimed exceptional count. The bounded change from λ-centering to (1/2)log log F(m) is absorbed in ω.

## Both signs persist on polynomial images

For sufficiently large odd p, 1/4≤λ_p≤3/4, so each sign can be forced by a choice of m mod p. Let z=c log H, c small, and independently prescribe for every such p≤z a residue with g_p(F(m))=1 (positive) or 0 (negative). The product modulus is ≤H^(1/4), and the forced centered contribution is (1/2)log log z+O_F(1) for either signed direction, by Mertens and the summable bias. Enforce nothing at the finitely many smaller exceptional primes; they cost O_F(1). Along the corresponding progression in I, each unforced p≤Y completes p-cycles with the correct mean, with total weighted remainder O(Y H^-3/4), since the progression has ≫H^(3/4) terms. The tail above Y remains uniformly o(1). Taking an argument at least as extreme as its signed progression mean supplies each witness.

This tests the method against sparse, structured inputs, where divisibility correlations might have been thought to explain atypically large leading-order errors. It excludes a positive proportion of such polynomial arguments as counterexamples, but cannot exclude isolated ones even on squares. In particular it does not supply the one-mode uniform estimate isolated in checkpoint 22. No GitHub issue, claim, or commit.

Nine polynomial-block Parseval and denominator checks passed.
