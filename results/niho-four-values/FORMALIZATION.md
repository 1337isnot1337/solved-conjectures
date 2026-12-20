# Lean formalization of the Niho four-valued package (partial)

This page covers the [partial classification](README.md) of four-valued binary Niho decimations. The Lean module `NihoFourValues` formalizes the **necessary parity test** of [SIEVE.md](SIEVE.md) in full, starting from the four-valued Walsh hypothesis. It also proves the identity linking Walsh sums to plane counts, two lemmas used in the infinite cases, and the elementary overlap argument at the end of [PRODUCT.md](PRODUCT.md). It does **not** formalize either infinite classification theorem: the maximal fourth value $`t=\sqrt q`$ and the exclusion for $`r`$ a signed power of two remain written proofs only.

[Lean source](../../lean/Conjectures/NihoFourValues.lean)

## Model

$`E`$ is any finite field of characteristic two with $`2^{2m}`$ elements, so $`q=2^m`$ and $`E=\mathbb F_{q^2}`$. Mathlib's `GaloisField 2 (2*m)` is one instance. The definitions are as follows.

- `absTr m x` is $`\sum_{i\lt 2m}x^{2^i}`$, the absolute trace $`\mathop{\mathrm{Tr}}_{E/\mathbb F_2}`$.
- `walsh m d a` is the integer $`\sum_{x\in E}(-1)^{\mathop{\mathrm{Tr}}(x^d-ax)}`$, with the sign read as $`1`$ when the trace is $`0`$ and $`-1`$ otherwise.
- `U E m` is $`\{u\in E:u^{q+1}=1\}`$ and `Fq E m` is $`\{x\in E:x^q=x\}`$.
- `lineCount E m d a` is the number $`M(a)`$ of $`u\in U`$ with $`\mathop{\mathrm{Tr}}_{E/\mathbb F_q}(u^d+au)=0`$. Equivalently, it counts the points of the projective graph $`\{[u:u^d]:u\in U\}`$ on the plane $`\mathop{\mathrm{Tr}}_{E/\mathbb F_q}(aX+Y)=0`$.
- `parityLhs r k ε` is $`r\sum_{i\in k}\epsilon_i2^i+\sum_{i\notin k}\epsilon_i2^i`$ for $`\epsilon:\mathrm{Fin}\ m\to\mathbb Z^\times`$, where $`i\in k`$ means `k.testBit i`.

The Niho exponent enters as $`d=1+s(q-1)`$, with $`s`$ and $`d`$ natural numbers. The spectrum hypothesis is the [Ranto–Rosendahl](https://doi.org/10.1109/TIT.2006.885455) shape quoted in the README. For every $`a\ne0`$ we assume $`W_d(a)\in\{-q,0,q,2^jq\}`$ with $`j\ge2`$ and $`2j\mid m`$. This published restriction is an explicit hypothesis and is not proved in Lean. The parity test needs only containment in this set, not exactly four values. It also never uses the coprimality of $`d`$ and $`q^2-1`$, so that hypothesis is omitted, which makes the Lean theorem stronger. The case $`j=1`$ is excluded, as in the source.

## Main theorems

**Lean excerpt**

```lean
theorem parity_test (s d : ℕ) (hd : d = 1 + s * (2 ^ m - 1)) (j : ℕ) (hj : 2 ≤ j)
    (hjm : 2 * j ∣ m)
    (hW : ∀ a : E, a ≠ 0 →
      walsh m d a ∈ ({-(2 ^ m : ℤ), 0, 2 ^ m, 2 ^ j * 2 ^ m} : Set ℤ))
    (r : ℤ) (hr : r ≡ 1 - 2 * s [ZMOD (2 ^ m + 1)]) (k : ℕ) (hk : k < 2 ^ m) :
    4 ∣ (univ.filter (fun ε : Fin m → ℤˣ => (2 ^ m + 1 : ℤ) ∣ parityLhs r k ε)).card
```

`NihoFourValues.parity_test` (with the field hypothesis `hE : Fintype.card E = 2 ^ (2 * m)`) is the necessary condition of SIEVE.md. For every $`m`$-bit mask $`k`$, the number of sign vectors solving

```math
 r\sum_{i\in k}\epsilon_i 2^i+\sum_{i\notin k}\epsilon_i 2^i\equiv0\pmod{q+1}
```

is divisible by four, so the number of solutions modulo global sign reversal is even. `NihoFourValues.parity_test_mod_sign` states the same thing directly. For any fixed position $`i_0`$, the solutions with $`\epsilon_{i_0}=1`$, one per sign class, are even in number.

The proof follows the written argument. `walsh_eq_lineCount` proves $`W_d(a)=q(M(a)-1)`$ by decomposing $`E^\times=\mathbb F_q^\times\cdot U`$ and evaluating additive character sums over $`\mathbb F_q`$. For $`a\in\mathbb F_q^\times`$ the count is $`1+2b`$, where $`b`$ is the number of inverse pairs $`\{u,u^{-1}\}`$ with $`D_r(u)=a`$. The hypothesis then makes $`b`$ zero or $`t/2`$, hence even (`fibre_even`). The Lean proof expands $`D_r(u)^k`$ by binary digits into signed monomials and pairs $`\epsilon`$ with $`-\epsilon`$. It evaluates $`\sum_{u\in U}u^e`$, which is $`1`$ if $`q+1\mid e`$ and $`0`$ otherwise, and compares the two sides in characteristic two (`parity_core`).

## Supporting theorems

- `walsh_eq_lineCount`: for $`d=1+s(q-1)`$ and every $`a\in E`$, $`W_d(a)=q\,(M(a)-1)`$. No spectrum hypothesis is used.
- `lineCount_mem`: under the spectrum hypothesis for $`a`$, $`M(a)\in\{0,1,2,t+1\}`$. This is the README's plane bound, restricted to the planes $`\mathop{\mathrm{Tr}}_{E/\mathbb F_q}(aX+Y)=0`$, and `lineCount_mem_Fq` gives $`M(a)\in\{1,t+1\}`$ when $`a\in\mathbb F_q`$. The classification of all planes of $`\mathop{\mathrm{PG}}(3,q)`$, and the reduction of the general plane to this family by scaling, are not formalized.
- `frac_linear_eq_pow`: if $`v\mapsto(\alpha v+\beta)/(\gamma v+\delta)`$ with $`\alpha\delta-\beta\gamma\ne0`$ agrees on $`U`$ with $`v\mapsto v^c`$, $`1\le c\le q`$, in the form $`(\gamma v+\delta)v^c=\alpha v+\beta`$, then $`c=1`$ or $`c=q`$. This is the last lemma of the maximal-value section of the README.
- `overlap_powers`: if $`m\ge4`$, $`r=2^l`$ with $`1\le l\le m/2`$, $`e=\sigma2^k`$ with $`\sigma=\pm1`$ and $`1\le k\lt m`$, and $`(r-1)e\equiv r+1\pmod{2^m+1}`$, then $`k=l`$ and $`2l=m`$. This is the final section of PRODUCT.md.

## Not formalized

- Theorem part 1, $`t=\sqrt q\Rightarrow r\equiv\pm\sqrt q`$. This needs the projective-graph and plane classification in $`\mathop{\mathrm{PG}}(3,q)`$, the reduction to a permutation $`w=z^e`$, and Rigby's Theorem 6.2, a published external result absent from Mathlib. It also needs the Desarguesian subplane coordinatization and the linearized-polynomial argument. Only the final lemma, `frac_linear_eq_pow`, is in Lean.
- Theorem part 2, $`r\equiv\pm2^l\Rightarrow t=\sqrt q`$. The product lemma, the evaluation of $`R_\lambda`$, the norm identity and the truncated-polynomial contradiction are not formalized. Only the overlap argument, `overlap_powers`, is in Lean.
- The direction-bound criterion, which relies on Ball's Theorem 1.1, and the corollary for $`m=2p`$.
- Theorem part 3 ($`m\le24`$). The [bounded C++ sieve](parity.cpp) is not formalized or replayed in Lean. Lean proves the parity condition it relies on, not its enumeration.
- The Ranto–Rosendahl restriction on the four values, which enters only as the hypothesis `hW`.

## Check

The module builds under the default lakefile with `lake build Conjectures.NihoFourValues`, using narrow Mathlib imports. It has no `sorry` and no custom axioms. `#print axioms` for `walsh_eq_lineCount`, `parity_test`, `parity_test_mod_sign`, `lineCount_mem_Fq`, `frac_linear_eq_pow` and `overlap_powers` reports only `propext`, `Classical.choice` and `Quot.sound`.
