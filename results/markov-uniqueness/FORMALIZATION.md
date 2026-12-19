# Lean formalization of the Markoff power bounds

The [Lean source](../../lean/Conjectures/MarkovUniquenessPowerBounds.lean) formalizes the partial theorem of [power-bounds.md](power-bounds.md) and the sufficient tests for uniqueness stated in the [overview](README.md). It proves the repository's argument with the written constants and assumes no external theorem. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

`IsSortedMarkoff x y z` means $`0\lt x\le y\le z`$ and $`x^2+y^2+z^2=3xyz`$ for natural numbers $`x,y,z`$. It is a sorted positive integer Markoff triple with largest entry $`z`$. The odd part of $`M`$ is written `M / 2 ^ M.factorization 2`, Mathlib's $`2`$-adic factorization exponent. A collision is two such triples `(a, b, M)` and `(c, d, M)` with `(a, b) ≠ (c, d)`.

## Main theorem

**Lean excerpt**

```lean
theorem markoff_collision_power_bounds {a b c d M : ℕ} (h1 : IsSortedMarkoff a b M)
    (h2 : IsSortedMarkoff c d M) (hne : (a, b) ≠ (c, d)) :
    (∃ E F : ℕ, Nat.Coprime E F ∧ E * F = M / 2 ^ M.factorization 2 ∧
      (3*M)^12 < 256 * E^41 ∧ (3*M)^12 < 256 * F^41) ∧
    (∀ D p e : ℕ, (D = 3*M + 2 ∨ D = 3*M - 2) → p.Prime → p ≠ 2 → p^e ∣ D →
      M ≤ 10^12 * (D / p^e)^11)
```

The two conjuncts are also stated separately as `collision_factor_split` and `collision_companion_bound`.

1. The odd part $`N`$ of $`M`$ factors as $`N=EF`$ with $`\gcd(E,F)=1`$, $`256E^{41}>(3M)^{12}`$ and $`256F^{41}>(3M)^{12}`$.
2. For $`D=3M\pm2`$ and any power $`P=p^e`$ of an odd prime dividing $`D`$, $`M\le 10^{12}(D/P)^{11}`$. Natural-number division is exact here because $`P\mid D`$. The case $`e=0`$ is included and holds trivially.

## Consequences

- `collision_factors_exceed`: both factors satisfy $`M^{12}\lt T^{41}`$, that is, $`T>M^{12/41}`$.
- `uniqueness_of_no_split`: if the odd part has no coprime split with both factor inequalities, then `(a, b) = (c, d)`.
- `uniqueness_of_companion_test`: if $`p^e\mid D`$ for an odd prime $`p`$, where $`D=3M-2`$ or $`D=3M+2`$, and $`10^{12}(D/p^e)^{11}\lt M`$, then `(a, b) = (c, d)`.
- `uniqueness_of_large_prime_power`: if a prime power $`p^j`$ divides $`N`$ and $`(N/p^j)^{41}\le M^{12}`$, then `(a, b) = (c, d)`. This is the integer form of the condition $`p^j\ge N/M^{12/41}`$.

## Proof structure

- `descent`, `no_common_prime`, `triple_coprime` and `sorted_cases` give the Vieta descent, pairwise coprimality, the base cases $`(1,1,1)`$ and $`(1,1,2)`$, and the bounds $`ab\le M\le 3ab`$. `normalize` reduces any collision to the ordering $`a\lt c\lt d\lt b\lt M`$, which is the structure `Collision`.
- `Collision.normA`, `Collision.normB` and `Collision.srin` are the norm equations $`U^2+3MUV+V^2=M^4`$ and Srinivasan's identity. `Collision.not_both` shows that no odd prime dividing $`M`$ divides both $`A`$ and $`B`$. `Collision.not3`, `Collision.not4` and `Collision.even_div` cover the residues modulo $`3`$ and $`4`$ and the even normalization $`s=2`$.
- `Collision.part1_core` defines $`F=\gcd(N,A)`$ and $`E=\gcd(N,B)`$. It proves $`EF=N`$ with coprime factors. `odd_sq_dvd` and `pair_bound` divide each pair by $`(sF)^2`$ or $`(sE)^2`$ to obtain coprime $`x,y`$ with $`x^2+y^2+3Mxy=T^4`$.
- `division_ordered` carries out the two successive divisions $`u=(x^2+y^2)/T`$ and $`v=(u^4-x^6)/y`$. It proves $`u\mid v^2+x^{10}`$ and treats $`v\lt0`$, $`v=0`$ and $`v>0`$ separately. The case $`v=0`$ uses the valuation argument at three. The conclusion is $`T^7\le256(xy)^{12}`$. `division_bound` combines this with $`T^4>3Mxy`$.
- `Collision.companion` chooses $`\tau`$ with $`P\mid S+\tau W`$ and proves $`S>W>0`$. It derives $`P\mid 9q^2(a^2-c^2)^2+4n^2`$. Lemmas `stage1` to `stage4` and `companion_core` give $`ak\le2q`$, $`c\lvert t\rvert\le61aq^2`$ with $`t\ne0`$ (`t_ne_zero`), $`2M\le153q^3c^4`$ and the nearest-integer bound $`M\le1116ac^3`$ when $`c>256q^2`$. All estimates are cleared of denominators and proved over $`\mathbb Z`$.

## Scope

This module covers the full partial theorem and its stated consequences. It does not prove Frobenius's uniqueness conjecture, which remains open. The [check script](check_power.py) is not used. The Lean proof establishes the identities and constants directly.

Build with `lake build Conjectures.MarkovUniquenessPowerBounds` from `lean/`. The module is not yet registered in `lean/Conjectures.lean`.
