# Lean formalization of the inverse switching classification

The target is Theorem 1 of the [written proof](PROOF.md). The Lean module [`InverseAPNSwitching`](../../lean/Conjectures/InverseAPNSwitching.lean) proves it in full, including the dimension count and the EA assertion. The proof follows the repository's own argument; no step of it is replaced by a hypothesis.

## Main theorems

**Lean excerpt**

```lean
theorem inverse_switch_isAPN_iff (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n) (u : GaloisField 2 n)
    (hu : u ≠ 0) (f : GaloisField 2 n → ZMod 2) :
    IsAPN (fun x => x⁻¹ + u * algebraMap (ZMod 2) (GaloisField 2 n) (f x)) ↔
      ∃ c : ZMod 2, ∃ A B : GaloisField 2 n,
        Algebra.trace (ZMod 2) (GaloisField 2 n) (B * u) = 0 ∧
          ∀ x, f x = c + Algebra.trace (ZMod 2) (GaloisField 2 n) (A * x + B * x⁻¹)
```

In words: let $`K=\mathbb F_{2^n}`$ with $`n\ge 3`$ odd, let $`I(x)=x^{-1}`$ with $`I(0)=0`$, and fix $`u\ne 0`$. For every Boolean $`f:K\to\mathbb F_2`$, the map $`I+uf`$ is APN exactly when $`f(x)=c+\mathrm{Tr}(Ax+BI(x))`$ for some $`c\in\mathbb F_2`$ and $`A,B\in K`$ with $`\mathrm{Tr}(Bu)=0`$.

**Lean excerpt**

```lean
theorem inverse_switch_card (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n) (u : GaloisField 2 n)
    (hu : u ≠ 0) :
    Nat.card {f : GaloisField 2 n → ZMod 2 //
      IsAPN (fun x => x⁻¹ + u * algebraMap (ZMod 2) (GaloisField 2 n) (f x))} = 2 ^ (2 * n)
```

There are exactly $`2^{2n}`$ such Boolean switches. The proof shows that $`(c,A,B)\mapsto c+\mathrm{Tr}(Ax+B/x)`$ is injective on the triples with $`\mathrm{Tr}(Bu)=0`$, and that half of $`K`$ has trace zero.

**Lean excerpt**

```lean
theorem inverse_switch_EA (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n) (u : GaloisField 2 n)
    (hu : u ≠ 0) (f : GaloisField 2 n → ZMod 2)
    (hAPN : IsAPN (fun x => x⁻¹ + u * algebraMap (ZMod 2) (GaloisField 2 n) (f x))) :
    ∃ φ : GaloisField 2 n ≃ₗ[ZMod 2] GaloisField 2 n,
      ∃ ℓ : GaloisField 2 n →ₗ[ZMod 2] GaloisField 2 n, ∃ d : GaloisField 2 n,
        ∀ x, x⁻¹ + u * algebraMap (ZMod 2) (GaloisField 2 n) (f x) = φ x⁻¹ + ℓ x + d
```

Every APN switch has the form $`\varphi\circ I+\ell+d`$ with $`\varphi`$ an invertible $`\mathbb F_2`$-linear map, $`\ell`$ an $`\mathbb F_2`$-linear map and $`d`$ a constant, so it is EA-equivalent to inversion. Here $`\varphi(w)=w+\mathrm{Tr}(Bw)u`$, an involution because $`\mathrm{Tr}(Bu)=0`$.

**Lean excerpt**

```lean
def inverseSwitchSubspace (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n) (u : GaloisField 2 n)
    (hu : u ≠ 0) : Submodule (ZMod 2) (GaloisField 2 n → ZMod 2)

theorem inverse_switch_finrank (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n) (u : GaloisField 2 n)
    (hu : u ≠ 0) :
    Module.finrank (ZMod 2) (inverseSwitchSubspace n hn h3 u hu) = 2 * n
```

The dimension statement is formalized directly. `inverseSwitchSubspace` has as carrier exactly the set of $`f`$ for which $`I+uf`$ is APN, and its construction proves that this set contains $`0`$ and is closed under addition and $`\mathbb F_2`$-scalars (using `inverse_switch_isAPN_iff` and additivity of the trace). `inverse_switch_finrank` derives $`\dim_{\mathbb F_2}=2n`$ from the count $`2^{2n}`$.

## Definitions

- `IsAPN F` says that for every $`a\ne 0`$ and every $`b`$ the set of solutions of $`F(x+a)+F(x)=b`$ has `Set.ncard` at most 2.
- The field is Mathlib's `GaloisField 2 n`, and the trace is `Algebra.trace (ZMod 2)`. A Boolean value enters the field through `algebraMap (ZMod 2)`. Lean's convention $`0^{-1}=0`$ gives exactly $`I(0)=0`$.
- The core argument is stated for any finite field `K` of characteristic two with $`2^n`$ elements, using the trace $`T(x)=\sum_{i\lt n}x^{2^i}`$. `trace_eq_T` connects it to `Algebra.trace` through `FiniteField.algebraMap_trace_eq_sum_pow`.

## Proof structure

1. `isAPN_iff_no4` and `switch_no4_iff`: APN is the four-point condition, and `inv_no4` shows that inversion is APN in odd dimension. Hence $`I+uf`$ is APN exactly when $`f`$ has even sum on every four distinct inputs with sum zero and reciprocal sum $`u`$. This is the Edel–Pott test.
2. `stepA` is identity (1). It sums each common-parameter pair of fibres of $`L_a(y)=y+y^2/a`$, using additive Hilbert 90 (`exists_of_T_eq_zero`).
3. `stepB` rewrites (1) as $`\sum_y g(y)(P_k(z)+P_k(z^{-1}))=0`$ for every $`z\ne 0`$.
4. The coefficient claim is `ext_Q`. A coefficient-extraction functional over $`K^\times`$ (`ext`, `sum_zp`) applied to the expanded Laurent polynomial (`Q_expand`) returns exactly $`y^{2k+1}`$. The exponent bookkeeping is `delta_vals`. The binary weight bound is `pc_key`, proved from Lucas' theorem (`pc_choose`). `moment_odd_zero` concludes that $`M_e=0`$ for $`e=2k+1`$ with $`1\le k\le q/4-2`$.
5. The rotation argument is `descent` and `orbit_trichotomy`, together with `M_pow` and `M_mod`. `M_vanish` kills every moment outside the orbits of $`0`$, $`1`$ and $`-1`$. `inversion` and `recover` give $`g(y)=M_0+\mathrm{Tr}(M_1/y)+\mathrm{Tr}(M_{q-2}y)`$ on $`K^\times`$.
6. `necessity_one` fixes $`\mathrm{Tr}(B)=0`$ from a zero-free quadruple (`exists_quad`) and $`f(0)=c`$ from the quadruple $`0,h,ht,h(1+t)`$. `necessity` scales to arbitrary $`u`$, and `sufficiency` gives the converse.

## Coverage

Theorem 1 is covered completely: the iff criterion, the count $`2^{2n}`$, the subspace property with dimension $`2n`$ and the EA assertion, for every odd $`n\ge 3`$ and every nonzero $`u`$.

Only the [affine orbit criterion](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/inverse-apn-switching/FORMALIZATION.md#affine-orbit-recognition) of Theorem 2 has been formalized. The full theorem needs [Kölsch's Theorem 7](https://arxiv.org/pdf/2008.08398) on CCZ-equivalence of the inverse, which is an external published result. It also needs the Gold-cube degree comparison and the formal notions of the CCZ and EA switching relations. The scope remarks on the Budaghyan–Carlet–Helleseth–Li–Sun questions are not formalized either.

## Affine orbit recognition

Prove2Me accepted the [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/live/inverse-apn-switching.lean) by [@Klebiano](https://prove2.me/submissions/6c4685a9-358c-448f-a0b3-7000279a84cc) on 26 December 2026. We matched the [statement](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/missions/inverse-apn-switching/goal.lean) and its [definitions](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/prove2me/Definitions/Def_Prove2MeAffineOrbitRecognition.lean) to the [theorem](https://prove2.me/theorems/b8a0ee45-20d4-5fd9-9f40-27fb3f2c2b34?view=graph) and checked the archived bytes against the submission. Verification uses Prove2Me’s Lean 4.33.1 check with [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The unchanged file has SHA-256 `890b1aa2b5e19dd85ed4b0965bb4ad2470a2bceaf686aefb048c671dea35ea2a`.

The accepted statement covers the affine orbit criterion in [Theorem 2 by OpenAI Codex and Cinna Davis](https://github.com/1337isnot1337/solved-conjectures/blob/560269ba4213a56063f21a89806e8ffb75ffd936/results/inverse-apn-switching/PROOF.md) for odd dimensions at least five. It concerns sets of the specified size with no four distinct points summing to zero. The proof of Theorem 1 in the shared Lean package remains separate. The passage to the two switching relations and the proof of nonconstancy remain outside the archived statement.

## Checks

`lake build Conjectures.InverseAPNSwitching` succeeds under the default lakefile (`-M4500`), and the single-file compile `lake env lean -DwarningAsError=true Conjectures/InverseAPNSwitching.lean` (run from `lean/`) reports no errors or warnings. The file ends with `#print axioms` for the four main theorems (`inverse_switch_isAPN_iff`, `inverse_switch_card`, `inverse_switch_finrank`, `inverse_switch_EA`). Each reports only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, no custom axiom and no `native_decide`.
