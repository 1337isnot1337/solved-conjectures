# Féray’s total-variation mixing reduction in Lean

For independent uniform permutations $`\sigma,\tau\in S_n`$, let $`W=\sigma\tau\sigma^2\tau^2`$. Lean identifies the finite word law in every degree. For sufficiently large degrees it derives the word’s total-variation rate and convergence from two representation-theoretic estimates. It also computes the ordinary character moment of the actual class-product law in every degree. [Written proof](PROOF.md#2-mixing-two-classes-with-few-cycles) · [Conditional rate and limit](../../lean/Conjectures/FerayWordMixingLimit.lean).

## Probability laws

For $`c\in S_n`$, let $`P_c`$ be the law of the ordered product of independent uniform draws from the conjugacy classes of $`c^2`$ and $`c`$. Let $`Q_c`$ be uniform on the permutations with the sign of $`c`$. Every output of the class product has the sign of $`c`$ because a square is even. The class-product law is the conditional word law given that $`\sigma\tau`$ has the class of $`c`$. Averaging $`P_c`$ over all permutations $`c`$ gives the unconditional word law. Each class receives weight equal to its size divided by $`n!`$. Averaging $`Q_c`$ over the same permutations gives the uniform law on $`S_n`$. Both identities include degrees zero and one, where the word is uniform on a singleton. [Class-product law](../../lean/Conjectures/FerayWordClassMixture.lean) · [Parity law](../../lean/Conjectures/FerayWordParityMixture.lean).

## Finite bound and conditional limit

Write $`D_n`$ for the word’s total variation from uniform, using half the sum of absolute differences of atom probabilities. Let $`C(g)`$ count all cycles, including fixed points. For $`n\ge1`$ and $`\varepsilon\ge0`$, suppose $`d_{\mathrm{TV}}(P_c,Q_c)\le\varepsilon`$ whenever $`C(c^2)\le8\log_2 n`$ and $`C(c)\le4\log_2 n`$. The finite reduction gives

```math
D_n\le\varepsilon+\frac{n+1}{n^4}.
```

The exceptional representatives contribute at most their probability because the total variation of two probability laws is at most one. [Convexity for finite mixtures](../../lean/Conjectures/FerayWordMixtureVariation.lean) · [Finite reduction](../../lean/Conjectures/FerayWordMixingReduction.lean) · [Exceptional probability](FORMALIZATION.md#cycle-counts-and-the-exceptional-event).

`TypicalClassMixing` requires a single constant $`M\ge0`$ such that, for all sufficiently large $`n`$, every representative satisfying both cutoffs has class-product error at most $`M(\log n)^2/n`$. Here $`\log`$ is natural. Under this hypothesis, `wordTV_isBigO_of_class_mixing` proves $`D_n=O((\log n)^2/n)`$ and `tendsto_wordTV_of_class_mixing` proves $`D_n\to0`$. The character calculation below proves this hypothesis from the two estimates below. The sharp leading term and the two limiting cycle laws remain in the written proof. [Limit module](../../lean/Conjectures/FerayWordMixingLimit.lean) · [Sharp asymptotic](SHARP-RATE.md) · [Tracking issue #585](https://github.com/1337isnot1337/solved-conjectures/issues/585).

## From character estimates to the word law

Let $`G=S_n`$, let $`\rho`$ be an irreducible complex representation with ordinary character $`\chi`$ and dimension $`d`$, and let $`I`$ be the identity on its space. For any $`g,h\in G`$, write $`P_{g,h}`$ for the product law of independent uniform elements of their conjugacy classes. Schur’s lemma and the trace give the two exact identities

```math
\frac{1}{\# [g]}\sum_{a\in[g]}\rho(a)=\frac{\chi(g)}{d}I,
\qquad
\sum_{z\in G}P_{g,h}(z)\chi(z)=\frac{\chi(g)\chi(h)}{d}.
```

Here $`[g]`$ denotes the conjugacy class of $`g`$. The second formula uses the same atom obtained by conditional counting for Féray’s inputs, with $`g=c^2`$ and $`h=c`$. Both identities hold for any finite group over the complex numbers. [Class average](../../lean/Conjectures/FerayWordCharacterClass.lean) · [Class-product character moment](../../lean/Conjectures/FerayWordCharacterMoment.lean).

Averaging the class-product moment over the uniform representative gives an exact formula for the original word in every degree. For $`X`$ uniform on $`S_n`$,

```math
\mathbf E\,\chi(W)=\frac{\mathbf E[\chi(X^2)\chi(X)]}{d_\chi}.
```

Lean also proves that the parity law has zero character moment for every irreducible of dimension greater than one. An irreducible on which all even permutations act trivially factors through the abelian sign quotient and has dimension one. Consequently the higher-dimensional moments of $`P_c-Q_c`$ equal those of $`P_c`$. [Word coefficient](../../lean/Conjectures/FerayWordCharacterMoment.lean) · [Parity coefficient](../../lean/Conjectures/FerayWordParityCharacter.lean) · [Centered class-product coefficient](../../lean/Conjectures/FerayWordCharacterTransfer.lean).

## The finite energy bound

The [general transfer theorem](../../lean/Conjectures/FerayWordCharacterTransfer.lean) accepts a finite family of irreducible representations and a bound on the energy of the difference between the laws. Lean now constructs the family and proves the bound. Write $`\chi_i`$ and $`d_i`$ for the ordinary character and dimension of each member of `NonlinearChar n`.

**Parity-coset energy.** For every $`c\in S_n`$, the squared difference of the class-product and parity probabilities satisfies the energy bound

```math
n!\sum_{z\in S_n}\big(P_c(z)-Q_c(z)\big)^2
\le \sum_i\left\lvert\sum_{z\in S_n}P_c(z)\chi_i(z)\right\rvert^2.
```

[Character inversion](../../lean/Conjectures/FerayWordCharacterBasis.lean) indexes the irreducible characters by distinct functions. Orthogonality makes the index finite. To prove completeness, Lean shows that a central function with zero moments gives a central element of the group algebra acting by a scalar of trace zero on each simple left ideal. Maschke’s theorem makes these ideals span the group algebra. Applying the action to its identity recovers the zero function. Subtracting the character expansion and checking its moments now gives inversion.

For a real class function fixed by inversion, multiplying this expansion by the function and summing gives a sum of squares of complex moments. The triangle inequality bounds that sum by the sum of squared absolute values. This suffices for the energy inequality. Every permutation is conjugate to its inverse, so the difference of the two class laws meets both hypotheses.

[Parity cancellation](../../lean/Conjectures/FerayWordParityEnergy.lean) eliminates each one-dimensional character. Its values square to one, so it is trivial on three-cycles and therefore on the alternating group. It is constant on the common sign fiber of the two laws. For higher dimensions the [parity moment vanishes](../../lean/Conjectures/FerayWordParityCharacter.lean). Thus `parity_coset_energy` holds in every degree, including zero and one, with one index per distinct irreducible character of dimension greater than one.

The written proof gives equality via Plancherel. For the mixing rate Lean uses the inequality above, Cauchy–Schwarz and the exact character moments. For the asymptotic comparison, $`n\ge2`$ and each parity coset has $`n!/2`$ elements. Combining these steps gives the two-class Diaconis–Shahshahani bound with summands $`\lvert\chi_i(c^2)\chi_i(c)\rvert^2/d_i^2`$ and left-hand side $`4d_{\mathrm{TV}}(P_c,Q_c)^2`$. The published bound uses normalized characters $`\chi_i/d_i`$. [Teyssier–Thévenin, Lemma 7.1, equations (7.3)–(7.4)](https://arxiv.org/html/2411.04347v4#S7.SS1).

## Two remaining estimates for mixing

The theorem [`typicalClassMixing_of_character_growth_and_zeta`](../../lean/Conjectures/FerayWordParityEnergy.lean) takes the following two estimates for all sufficiently large $`n`$.

**Character growth.** One constant $`A`$ bounds the **ordinary** characters uniformly over all $`g\in S_n`$ and all indices $`i`$ by

```math
\lvert\chi_i(g)\rvert\le d_i^{(\log C(g)+A)/\log n}.
```

The cycle count includes fixed points. The universal error in the exponent of Theorem 1.7 supplies $`A`$. [Teyssier–Thévenin, Theorem 1.7](https://arxiv.org/html/2411.04347v4#S1.SS3).

**Reciprocal dimensions.** One constant $`B`$ bounds $`\sum_i d_i^{-1}\le B/n`$. Liebeck and Shalev prove that the sum over **all** irreducibles is $`2+O(1/n)`$ at exponent one. The trivial and sign terms contribute exactly two for $`n\ge2`$. [Liebeck–Shalev, Theorem 1.1](https://www.ma.imperial.ac.uk/~mwl/fuchs.pdf#page=3) · [Teyssier–Thévenin, equation (6.3)](https://arxiv.org/html/2411.04347v4#S6.SS2).

For representatives satisfying the two cycle cutoffs, put $`K=8/\log 2`$ and $`q=(\log(K\log n)+A)/\log n`$. Eventually $`0\le q\le1/4`$. With $`s=2-4q`$, summing the character bounds gives

```math
4d_{\mathrm{TV}}(P_c,Q_c)^2
\le \sum_i d_i^{-s}
\le \left(\sum_i d_i^{-1}\right)^s
= O\!\left(\frac{(\log n)^4}{n^2}\right).
```

The square root gives a single constant for every representative satisfying the cutoffs. The finite mixture bound then yields $`D_n=O((\log n)^2/n)`$ and $`D_n\to0`$. Lean verifies these deductions conditional on the two remaining estimates. [Estimate for the character sum](../../lean/Conjectures/FerayWordSpectralEstimate.lean) · [Transfer for actual representations](../../lean/Conjectures/FerayWordCharacterTransfer.lean).

## Independent review

Lean checked by reflexivity that the word masses and the entire `wordTV` function agree with the declarations in the posted Prove2Me definition. An independent exact-rational calculation tested all 533,418 ordered inputs through degree six, all 874 output atoms and all 8,904 pairs of an input conjugacy class and an output permutation. Direct word counts agreed with both the conditional and averaged formulas. In degree six the word’s total variation is $`97/720`$, below the mean conditional distance $`1297/6480`$. [Original mission definition](../../integrations/prove2me/Definitions/Def_Prove2MeConjugatePower.lean) · [Problem and mathematical audit](AUDIT.md).

An independent exact calculation enumerated all 43 ordered class pairs $`([c^2],[c])`$ in degrees two through seven. It counted 1,609,330 ordered draws, compared 84,502 output probabilities with their parity targets and computed the ordinary irreducible characters by the Murnaghan–Nakayama rule. The Plancherel energy identity and the total-variation inequality held for every class pair. Independently, 9,246 nontrivial, nonsign representation dimensions in degrees three through 25 gave 115 numerical checks of the finite sum near and at both exponent boundaries, plus 80 checks of the scaling calculation.

The earlier independent finite calculations support the energy formula. This Lean extension has had no separate independent review. The [temporary review policy](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applies to this checkpoint.

## Verification

From the repository root, with the pinned Lean toolchain and Lake available, fetch the Mathlib imports and run the scoped verifier.

```sh
(cd lean && awk '$1 == "import" && $2 ~ /^Mathlib\./ {print $2}' Conjectures/Feray*.lean |
  sort -u | xargs lake exe cache get)
python3 scripts/verify_feray_word_fibers_candidate.py
```

The [scoped verifier](../../scripts/verify_feray_word_fibers_candidate.py) passed on homelab with Lean 4.35.0. It compiled all 19 modules with warnings treated as errors and replayed their full local import closure with the stock kernel. The audit covered 361 owned declarations, including 259 theorems and 157 private declarations, and required 47 named theorem endpoints. Only `propext`, `Classical.choice` and `Quot.sound` occurred as transitive axioms. The verifier recorded 22 source and toolchain hashes and 152 compiled file hashes. The declaration inventory has SHA-256 `f89d1930bba8678f32f354064e19e3939d076453690543cc7a9d067e97014378`. [Research checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/95ae2acd36d422efe83c7f7fc4c0c558ac20210c).

### Earlier seventeen-module verification

The research and publication checkouts passed strict compilation under Lean 4.35.0 and stock-kernel replay of all 17 modules. Each scoped run audited 317 owned declarations, including 228 theorems and 129 private declarations, and checked 41 named theorem endpoints. Each verified 20 source or toolchain file hashes and 136 compiled output hashes. The only transitive axioms were `propext`, `Classical.choice` and `Quot.sound`. Both declaration inventories had SHA-256 `728db40359d4f83c8af98ae4e364f87da53c701c99648e131cf7022d095470b7`. [Seventeen-module verifier](https://github.com/1337isnot1337/solved-conjectures/blob/f99c18567acb7bf2cfb4543902eb248a999509b0/scripts/verify_feray_word_fibers_candidate.py).

### Earlier twelve-module verification

At commit `688df1e07`, the research and publication checkouts passed strict compilation under Lean 4.35.0. Both audits recorded 259 owned declarations, including 180 theorems and 92 private declarations, with 31 required theorem endpoints. The stock kernel replayed all 12 modules and the verifier recorded hashes for 96 compiled output files. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. The declaration inventory had SHA-256 `696b1aac689e29eaf2537958d1691a128da038d93fd7cad733dc3416cc24b155` in both runs. [Twelve-module verifier](https://github.com/1337isnot1337/solved-conjectures/blob/688df1e07ccac57740c23805c43dac037c53e44a/scripts/verify_feray_word_fibers_candidate.py) · [Archived theorem and verification instructions](https://github.com/1337isnot1337/solved-conjectures/blob/688df1e07ccac57740c23805c43dac037c53e44a/results/feray-conjugate-power-word/MIXING-REDUCTION.md).
