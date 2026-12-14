# Féray’s total-variation mixing reduction in Lean

For independent uniform permutations $`\sigma,\tau\in S_n`$, let $`W=\sigma\tau\sigma^2\tau^2`$. Lean identifies the finite word law in every degree. For sufficiently large degrees it derives the word’s total-variation rate and convergence from three representation-theoretic estimates. It also computes the ordinary character moment of the actual class-product law in every degree. [Written proof](PROOF.md#2-mixing-two-classes-with-few-cycles) · [Conditional rate and limit](../../lean/Conjectures/FerayWordMixingLimit.lean).

## Probability laws

For $`c\in S_n`$, let $`P_c`$ be the law of the ordered product of independent uniform draws from the conjugacy classes of $`c^2`$ and $`c`$. Let $`Q_c`$ be uniform on the permutations with the sign of $`c`$. Every output of the class product has the sign of $`c`$ because a square is even. The class-product law is the conditional word law given that $`\sigma\tau`$ has the class of $`c`$. Averaging $`P_c`$ over all permutations $`c`$ gives the unconditional word law. Each class receives weight equal to its size divided by $`n!`$. Averaging $`Q_c`$ over the same permutations gives the uniform law on $`S_n`$. Both identities include degrees zero and one, where the word is uniform on a singleton. [Class-product law](../../lean/Conjectures/FerayWordClassMixture.lean) · [Parity law](../../lean/Conjectures/FerayWordParityMixture.lean).

## Finite bound and conditional limit

Write $`D_n`$ for the word’s total variation from uniform, using half the sum of absolute differences of atom probabilities. Let $`C(g)`$ count all cycles, including fixed points. For $`n\ge1`$ and $`\varepsilon\ge0`$, suppose $`d_{\mathrm{TV}}(P_c,Q_c)\le\varepsilon`$ whenever $`C(c^2)\le8\log_2 n`$ and $`C(c)\le4\log_2 n`$. The finite reduction gives

```math
D_n\le\varepsilon+\frac{n+1}{n^4}.
```

The exceptional representatives contribute at most their probability because the total variation of two probability laws is at most one. [Convexity for finite mixtures](../../lean/Conjectures/FerayWordMixtureVariation.lean) · [Finite reduction](../../lean/Conjectures/FerayWordMixingReduction.lean) · [Exceptional probability](FORMALIZATION.md#cycle-counts-and-the-exceptional-event).

`TypicalClassMixing` requires a single constant $`M\ge0`$ such that, for all sufficiently large $`n`$, every representative satisfying both cutoffs has class-product error at most $`M(\log n)^2/n`$. Here $`\log`$ is natural. Under this hypothesis, `wordTV_isBigO_of_class_mixing` proves $`D_n=O((\log n)^2/n)`$ and `tendsto_wordTV_of_class_mixing` proves $`D_n\to0`$. The character calculation below proves this hypothesis from three explicit inputs. The sharp leading term and the two limiting cycle laws remain in the written proof. [Limit module](../../lean/Conjectures/FerayWordMixingLimit.lean) · [Sharp asymptotic](SHARP-RATE.md) · [Tracking issue #585](https://github.com/1337isnot1337/solved-conjectures/issues/585).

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

The theorem `typicalClassMixing_of_class_spectrum` takes a finite family of actual irreducible complex representations in each degree. For the written application the family consists of all the irreducibles except the trivial and sign representations. Write $`\chi_i`$ and $`d_i`$ for their ordinary characters and dimensions. Lean requires the following three inequalities for all sufficiently large $`n`$.

**Parity-coset energy.** For every $`c\in S_n`$, the squared difference of the class-product and parity probabilities satisfies the energy bound

```math
n!\sum_{z\in S_n}\big(P_c(z)-Q_c(z)\big)^2
\le \sum_i\left\lvert\sum_{z\in S_n}P_c(z)\chi_i(z)\right\rvert^2.
```

In the written proof, finite-group Plancherel and cancellation of the trivial and sign components give equality. Lean proves the Cauchy–Schwarz step from total variation to the left-hand side and evaluates the moments on the right. For the asymptotic comparison, $`n\ge2`$ and each parity coset has $`n!/2`$ elements. Combining the energy bound with the two checked steps gives the two-class Diaconis–Shahshahani bound with summands $`\lvert\chi_i(c^2)\chi_i(c)\rvert^2/d_i^2`$ and left-hand side $`4d_{\mathrm{TV}}(P_c,Q_c)^2`$. The published bound uses normalized characters $`\chi_i/d_i`$. [Teyssier–Thévenin, Lemma 7.1, equations (7.3)–(7.4)](https://arxiv.org/html/2411.04347v4#S7.SS1).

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

The square root gives a single constant for every representative satisfying the cutoffs. The finite mixture bound then yields $`D_n=O((\log n)^2/n)`$ and $`D_n\to0`$. Lean verifies these deductions with the three inequalities as hypotheses. Instantiating the complete symmetric-group family and supplying its energy, character and zeta estimates remain open in Lean. [Estimate for the character sum](../../lean/Conjectures/FerayWordSpectralEstimate.lean) · [Transfer for actual representations](../../lean/Conjectures/FerayWordCharacterTransfer.lean).

## Independent review

Lean checked by reflexivity that the word masses and the entire `wordTV` function agree with the declarations in the posted Prove2Me definition. An independent exact-rational calculation tested all 533,418 ordered inputs through degree six, all 874 output atoms and all 8,904 pairs of an input conjugacy class and an output permutation. Direct word counts agreed with both the conditional and averaged formulas. In degree six the word’s total variation is $`97/720`$, below the mean conditional distance $`1297/6480`$. [Original mission definition](../../integrations/prove2me/Definitions/Def_Prove2MeConjugatePower.lean) · [Problem and mathematical audit](AUDIT.md).

An independent exact calculation enumerated all 43 ordered class pairs $`([c^2],[c])`$ in degrees two through seven. It counted 1,609,330 ordered draws, compared 84,502 output probabilities with their parity targets and computed the ordinary irreducible characters by the Murnaghan–Nakayama rule. The Plancherel energy identity and the total-variation inequality held for every class pair. Independently, 9,246 nontrivial, nonsign representation dimensions in degrees three through 25 gave 115 numerical checks of the finite sum near and at both exponent boundaries, plus 80 checks of the scaling calculation.

## Verification

From the repository root, with the pinned Lean toolchain and Lake available, fetch the Mathlib imports and run the scoped verifier.

```sh
(cd lean && awk '$1 == "import" && $2 ~ /^Mathlib\./ {print $2}' Conjectures/Feray*.lean |
  sort -u | xargs lake exe cache get)
python3 scripts/verify_feray_word_fibers_candidate.py
```

The research and publication checkouts passed strict compilation under Lean 4.35.0 and stock-kernel replay of all 17 modules. Each scoped run audited 317 owned declarations, including 228 theorems and 129 private declarations, and checked 41 named theorem endpoints. Each verified 20 source or toolchain file hashes and 136 compiled output hashes. The only transitive axioms were `propext`, `Classical.choice` and `Quot.sound`. Both declaration inventories had SHA-256 `728db40359d4f83c8af98ae4e364f87da53c701c99648e131cf7022d095470b7`. [Current scoped verifier](../../scripts/verify_feray_word_fibers_candidate.py).

### Earlier twelve-module verification

At commit `688df1e07`, the research and publication checkouts passed strict compilation under Lean 4.35.0. Both audits recorded 259 owned declarations, including 180 theorems and 92 private declarations, with 31 required theorem endpoints. The stock kernel replayed all 12 modules and the verifier recorded hashes for 96 compiled output files. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. The declaration inventory had SHA-256 `696b1aac689e29eaf2537958d1691a128da038d93fd7cad733dc3416cc24b155` in both runs. [Twelve-module verifier](https://github.com/1337isnot1337/solved-conjectures/blob/688df1e07ccac57740c23805c43dac037c53e44a/scripts/verify_feray_word_fibers_candidate.py) · [Archived theorem and verification instructions](https://github.com/1337isnot1337/solved-conjectures/blob/688df1e07ccac57740c23805c43dac037c53e44a/results/feray-conjugate-power-word/MIXING-REDUCTION.md).
