# Lean formalization of Simon's Tricomi determinant conjecture

[Overview](README.md) · [Proof](PROOF.md) · [Lean source](../../lean/Conjectures/SimonTricomiWronskian.lean)

The Lean module proves the full theorem of the written proof, for every order
$`n\ge1`$ and all real $`b,d\gt0`$ above Simon's staircase. The final statement is
`SimonTricomiWronskian.simon_tricomi_conjecture`. It has no assumed identities or
analytic hypotheses, and its only transitive axioms are `propext`,
`Classical.choice` and `Quot.sound`.

**Lean excerpt**

```lean
theorem simon_tricomi_conjecture (n : ℕ) (hn : 1 ≤ n) {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hstair : AboveStaircase n d b) :
    (∀ z : ℝ, 0 < z → DifferentiableAt ℝ (simonDet n b d) z ∧ 0 < simonDet n b d z ∧
      deriv (simonDet n b d) z < 0) ∧
    StrictAntiOn (simonDet n b d) (Ioi 0) ∧
    (d ≤ n → ∀ z : ℝ, 0 < z → deriv (simonDet n b d) z / simonDet n b d z < -b / z)
```

## Definitions

- `rising x i` is the rising factorial $`(x)_i`$, the value at $`x`$ of Mathlib's
  `ascPochhammer`. The lemma `rising_eq_prod` gives the product formula.
- `tricomiPsi a c z` is $`\Psi(a,c,z)`$, defined by the Laplace integral
  below. The theorem `tricomiPsi_integrable` proves that the integral converges for
  $`a,z\gt0`$ and every real $`c`$, so Lean's default value for a divergent
  integral is never used in the statements about positive $`b`$ and $`z`$.
- `simonDet n b d z` is $`D^n_{b,d}(z)`$, the determinant of the
  $`(n+1)\times(n+1)`$ matrix with entries
  $`(d-n+j)_i\,\Psi(b,b+1-d+n-i-j,z)`$.
- `staircase n` transcribes $`\mathcal E_n`$ from
  [page 4 of Simon's paper](https://arxiv.org/pdf/1207.6464#page=4), and
  `AboveStaircase n d b` is his relation $`(d,b)\succ\mathcal E_n`$. The
  theorem `aboveStaircase_iff` proves that it is equivalent to
  $`\lfloor b\rfloor+\lfloor d\rfloor\ge n-1`$ for positive $`b`$ and $`d`$.

```math
\Psi(a,c,z)=\frac1{\Gamma(a)}\int_0^\infty e^{-zt}t^{a-1}(1+t)^{c-a-1}\,dt
```

## Theorems

| Lean theorem | Content |
| --- | --- |
| `simon_tricomi_conjecture` | All conclusions, with the staircase hypothesis |
| `simon_tricomi_determinant` | Differentiability, positivity and negative derivative, with the floor hypothesis |
| `simon_tricomi_strictAntiOn` | Strict decrease on the positive half-line |
| `simon_tricomi_logDeriv_lt` | Logarithmic derivative below $`-b/z`$ when $`d\le n`$ |
| `simonDet_derivative_identity` | Identity (2) of the written proof for every real $`d`$ |
| `simonAuxDet_eq_simonDet` | $`F`$ is a determinant of the same family when $`b\gt1`$ |
| `simonDet_tendsto` | The limit (6), for every real $`d`$ |
| `simonRatio_strictAntiOn` | $`z^bD^n_{b,d}/D^{n-1}_{b,d+1}`$ strictly decreases when $`d\lt n`$ |
| `simonRatio_eq_factorial` | The same ratio equals $`n!`$ when $`d=n`$ |
| `simonRatio_tendsto` | The ratio tends to $`n!`$ at infinity |

The identity and ratio theorems write the order as `m + 1`, which covers every
$`n\ge1`$. The auxiliary determinant $`F`$ is `simonAuxDet`.

## Differences from the written proof

The derivative identity is proved without orthogonal polynomials or complex
continuation. The theorem `hankel_quadratic` is an identity for Hankel matrices of
an arbitrary real sequence, proved with adjugates and row and column operations.
Column scaling turns it into `formal_identity_generic`, the weighted identity
for arbitrary slots $`v_k`$ when no $`a+k`$ vanishes, where $`a=d-n`$. For fixed
slots both sides are polynomials in $`a`$, so `formal_identity` follows for every
real $`a`$ by continuity. Integration by parts and differentiation under the
integral then identify the slots with $`\Psi`$.

When $`d\gt n`$ the determinant is a Gram determinant by Kummer's transformation,
proved as `kummer` with Fubini's theorem. The derivative is negative by induction
on $`n`$ and positivity of a moment quadratic form. The induction for $`d\le n`$,
including the edge case $`0\lt b\lt1`$, $`d=n-1`$, follows the written proof.

## Scope

The module covers the theorem in PROOF.md and the ratio statements in the
overview. It concerns the first derivative only and says nothing about higher
derivative signs. The function $`\Psi`$ is defined by its integral for a positive
first parameter; its differential equation and its connection formula with other
hypergeometric functions are not used or formalized.
