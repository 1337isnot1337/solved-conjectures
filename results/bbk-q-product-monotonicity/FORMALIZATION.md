# Lean formalization of the positivity theorem

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this Lean formalization with Claude Opus 5.6 in [#4041](https://github.com/1337isnot1337/solved-conjectures/pull/4041).

The targets are Conjectures 5.1 and 5.2 of K. Banerjee, K. Bringmann and W. J. Keith, *On a conjecture of Andrews and Bachraoui*, [arXiv:2601.04014v1](https://arxiv.org/abs/2601.04014v1), with the argument of the [written proof](PROOF.md). Theorems 1 and 2 of that proof and Conjecture 5.1 are proved in full, without hypotheses. The finite computations run in the Lean kernel.

All statements are in the namespace `BBKQProductMonotonicity`, with formal power series over the integers.

## Definitions

The products come from the [formalization of Conjecture 5.4](../bbk-nonnegative-numerators/FORMALIZATION.md), namespace `BbkNonnegativeNumerators`. `G_mul_denominator` and `P_mul_denominator` are the identities below after multiplication by the denominator. There `G k n` is

```math
G_{k,n}(q)=\frac{(q^{2k-1};q^2)_n}{(q;q^2)_{n+1}}
```

and `P a b` is

```math
P_{a,b}(q)=\frac{\prod_{j=1}^{a-1}(1-q^{2b+1+2j})}{\prod_{j=1}^{a}(1-q^{2j+1})} .
```

- `y a b m` is the coefficient $`y(m)`$ of $`q^m`$ in $`(1-q^3)P_{a,b}`$.
- `cQ a b` is the number $`c`$, the residue at $`q=1`$. `s a b m` is the periodic sequence $`s_m`$, and `PhiSum a b` is $`\Phi`$, the sum of the absolute values of the residues at the other poles.
- `Dfun A B σ θ` is $`D(\sigma,\theta)`$, and `psi A B σ θ` is $`\psi(\theta)`$. Here $`A=a-1`$ and $`B=b-1`$.

## The main theorems

- `theorem_1` (Conjecture 5.2): for $`n\ge1`$ and $`k\ge n+1`$ every coefficient of $`G_{k,n}-G_{k+1,n-1}`$ is nonnegative.
- `G_coeff_nonneg` (Conjecture 5.1): for $`k\ge1`$ and $`n\ge0`$ every coefficient of $`G_{k,n}`$ is nonnegative.
- `theorem_2`: for $`1\le a\le b`$ and $`(a,b)\ne(2,2)`$ every coefficient of $`P_{a,b}`$ is nonnegative. `theorem_2_iff` adds that this fails for $`(2,2)`$, and `coeff_P_two_two` says that the coefficient of $`q^7`$ in $`P_{2,2}`$ is $`-1`$.

**Lean excerpt**

```lean
theorem theorem_1 {k n : ℕ} (hn : 1 ≤ n) (hk : n + 1 ≤ k) (m : ℕ) :
    0 ≤ coeff m (G k n - G (k + 1) (n - 1))
```

## Statements of the written proof

- `simple_poles`, `reciprocity` and `coeff_eq_s_of_degree_lt`: the facts of Section 1, with formula (1.1).
- `lemma_2_1` and `proposition_2_2`: Lemma 2.1 and Proposition 2.2. The Lean proof of the proposition uses a sumset theorem of Olson in place of the bounds of Schur and of Erdős and Graham. That theorem is proved in the formalization of Conjecture 5.4.
- `y_eq_integral`: formula (4.1), as an integral over $`[0,\pi]`$. `formula_4_3`, `formula_5_1`, `formula_5_1_h` and `formula_5_2`: formulas (4.3), (5.1) and (5.2).
- `lemma_5_1_E` and `lemma_5_1`, `lemma_5_2`, `lemma_5_3`, `lemma_5_4_i` and `lemma_5_4_ii`, `lemma_5_5_i` and `lemma_5_5_ii`: Lemmas 5.1 to 5.5. Lemmas 5.3, 5.4 (ii) and 5.5 (ii) assume $`80\le A\le B`$, as Section 4 does. `lemma_5_5_ii` is stated for $`\sigma>0`$, and `lemma_5_5_ii'` includes $`\sigma=0`$.
- `third_computation`: the third computation of Section 3, for $`81\le a\le b`$ and $`m\le5264`$, as stated there.
- `lemma_8_1`: Lemma 8.1. `phi_le`: $`\Phi\le0.39\,c`$ for $`16\le a\le b`$.
- `nonneg_of_center`: the last step of Section 8, from (8.2) to the coefficients above the middle degree.

## How Theorem 2 is proved

The Lean proof follows the plan of the written proof, but it divides the pairs differently, so that the kernel computations stay small.

- **Small or very large.** If $`a\le15`$ or $`2a^2+a\le2b+3`$, explicit numerators or `lemma_2_1` give the result.
- **Exact computation.** In the ranges below `lowerHalf_first`, `lowerHalf_second` and `lowerHalf_third` prove $`0\le p_m\le0.61\,c`$ for $`m\le(a-1)(b-1)-2`$. The reflection law gives the other coefficients. The written proof has $`0.6`$ in place of $`0.61`$.
  - $`16\le a\le36`$ and $`a\le b`$ with $`2b+4\le2a^2+a`$.
  - $`37\le a\le80`$ and $`a\le b`$ with $`b\le4a-4`$ or $`(a-1)(b-1)\le6401`$.
  - $`81\le a\le120`$ and $`a\le b\le2a-2`$.
- **Saddle point.** All other pairs are in `P_nonneg_of_center`. `y_nonneg_low` is the third computation of Section 3 for these pairs and for all $`81\le a\le b`$: $`y(m)\ge0`$ for $`m\le6400`$ in the lower half. For $`m\ge6400`$ in the lower half `y_nonneg` and `y_ge` are the saddle point bound.

With $`t=(a-1)(b-1)-m\ge0`$ the bound `y_ge` is

```math
\pi\,y(m)\ge\frac{3\kappa\,c\,e^{-t/80}}{(b-1)\sqrt{a-1}} ,
```

where $`\kappa=0.3`$ for $`a\le81`$ and $`\kappa=0.02`$ for larger $`a`$. It takes the place of (7.5) and (8.1). The proof uses a contour shift, the saddle point and explicit estimates on the main and outer arcs, and all of these are proved in Lean.

## Differences from the written proof

The theorems above do not depend on the following parts of the written proof, and Lean does not prove them as stated there.

- The intermediate estimates of Sections 6 and 7, formulas (7.1) to (7.4) among them, and the interval certificates of `cert.py` for them. The Lean proof has its own estimates with other constants.
- The strict inequality (4.2) for all $`81\le a\le b\le a^2+3a-1`$ and $`m\ge5264`$, and formulas (7.5) and (8.1) with their constants. The saddle point bound in Lean starts at $`m=6400`$ and applies to the pairs in the last item above, without the upper limit for $`b`$.
- The bounds of Section 3 for $`p_m`$ with the constant $`0.6`$, and the lower half computation for pairs outside the ranges above.
- The bound $`\Phi\le0.39\,c`$ for $`6\le a\le15`$, which `phi.py` certifies. Lean has it for $`a\ge16`$ and does not need it for smaller $`a`$.

[Lean source](../../lean/Conjectures/BBKQProductMonotonicity.lean), with submodules in the folder [BBKQProductMonotonicity](../../lean/Conjectures/BBKQProductMonotonicity).
