# Lean formalization of the binary Sidon space theorem

The final statement is `BinarySidonSpaces.no_binary_sidon_space`. For every $`k\ge4`$ and every $`\mathbb F_2`$-subspace $`V`$ of dimension $`k`$ in `GaloisField 2 (2 * k)`, a model of $`\mathbb F_{2^{2k}}`$, it gives an element $`t\notin\{0,1\}`$ with $`\dim_{\mathbb F_2}(V\cap tV)\ge2`$. So $`V`$ is not a Sidon space. Here $`tV`$ is Mathlib's pointwise action `t • V` on `Submodule (ZMod 2) _`, and the dimension is `Module.finrank (ZMod 2)` of the infimum `V ⊓ t • V`.

**Lean excerpt**

```lean
theorem no_binary_sidon_space (k : ℕ) (hk : 4 ≤ k)
    (V : Submodule (ZMod 2) (GaloisField 2 (2 * k))) (hV : Module.finrank (ZMod 2) V = k) :
    ∃ t : GaloisField 2 (2 * k), t ≠ 0 ∧ t ≠ 1 ∧
      2 ≤ Module.finrank (ZMod 2) ↥(V ⊓ t • V)
```

The general form `BinarySidonSpaces.exists_large_intersection` proves the same conclusion for any finite field `E` of characteristic two with $`2^{2k}`$ elements and an `Algebra (ZMod 2) E` structure. The Galois field theorem only supplies the cardinality through `GaloisField.card`.

## What the module proves

The module follows the argument in [the written proof](PROOF.md) for every $`k\ge4`$, with no hypothesis standing in for a step of it.

- `sidonRatio_of_finrank` turns the negated conclusion into the ratio property `SidonRatio V`: distinct ordered pairs of distinct nonzero vectors have distinct quotients.
- `card_Ms` counts the missing ratios: $`\lvert M\rvert=3q-4`$, where $`q=2^k`$.
- `P_eq_zero_of_wt` and `sum_pow_subspace_eq_zero` give the power-sum vanishing. The binary digits of an exponent are handled as finite sets (`bits`, `bs`), and Lucas's theorem modulo two appears as `coeff_X_add_one_pow_bs`.
- `Setup.key` proves $`c=p_{q-1}\ne0`$ and the polynomial identity $`J\cdot S_1=c\,(X^N-1)(X^q+1)`$, where $`N=\lvert E\rvert-1`$ and $`S_1=\sum_{0\le j\lt N-q+2} p_{q-1+j}X^j`$ is the truncated power-sum polynomial (so $`S_1/c`$ is a truncation of the written proof's normalized series $`U`$, and the identity holds exactly, not only modulo a power of $`X`$). `Setup.J_eq` and `Setup.G_eq` give the reciprocal splitting of $`J=(X+1)^2F`$ and the explicit form of $`G=X^2J`$.
- `Setup.b_mid`, `Setup.trans_q`, `Setup.d_eq`, `Setup.d_ne_zero` and `Setup.b_frob` prove the coefficient relations from translation. These are $`b_i=0`$ for $`2\le i\le k-2`$, $`b_0=b^2`$, $`d=b_1=1+b+b^2\ne0`$ and $`b^q=b`$.
- `Setup.eval_Gp` and `Tf_frob` show that every square root $`x`$ of an element of $`M\cup\{1\}`$ satisfies $`T(x,x^q)=T(x^q,x)=0`$.
- `det_Nm_props` and `eval_det_Nm` work with the $`10\times10`$ resultant matrix `Nm`. After its first two columns are divided by $`X^2`$, its determinant has degree at most 44 with leading coefficient $`d^6`$, and it vanishes at each such $`x`$.
- `Setup.false` concludes the proof. The $`3q-3\ge45`$ distinct roots exceed the degree bound.

The determinants of the polynomial matrices are wrapped in the opaque definitions `DN` and `DA` (`irreducible_def`). This stops the kernel from unfolding a determinant of order ten over a polynomial ring when it compares instance paths. It changes no statement.

## Coverage and checks

The module covers the nonexistence theorem in full. The consequences for cyclic orbit codes in the [landing page](README.md) are not formalized, and neither is the small-dimension discussion for $`k\le3`$.

`lake build Conjectures.BinarySidonSpaces` succeeds under the pinned toolchain. The file also compiles with `-DwarningAsError=true`. It contains no `sorry`, `admit`, `native_decide` or custom axiom. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for both `no_binary_sidon_space` and `exists_large_intersection`.

[Lean source](../../lean/Conjectures/BinarySidonSpaces.lean)
