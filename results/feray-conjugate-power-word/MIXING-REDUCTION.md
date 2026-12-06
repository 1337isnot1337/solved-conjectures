# Féray’s total-variation mixing reduction in Lean

For independent uniform permutations $`\sigma,\tau\in S_n`$, let $`W=\sigma\tau\sigma^2\tau^2`$. Lean proves the finite identities below in every degree and derives the mixing rate and limit from one explicit hypothesis, `TypicalClassMixing`. This hypothesis is the estimate established in Section 2 of the written proof using characters and the Witten zeta function. [Written proof](PROOF.md#2-mixing-two-classes-with-few-cycles) · [Conditional rate and limit](../../lean/Conjectures/FerayWordMixingLimit.lean).

## Probability laws

For $`c\in S_n`$, let $`P_c`$ be the law of the ordered product of independent uniform draws from the conjugacy classes of $`c^2`$ and $`c`$. Let $`Q_c`$ be uniform on the permutations with the sign of $`c`$. Every output of the class product has the sign of $`c`$ because a square is even. The class-product law is the conditional word law given that $`\sigma\tau`$ has the class of $`c`$. Averaging $`P_c`$ over all permutations $`c`$ gives the unconditional word law. Each class receives weight equal to its size divided by $`n!`$. Averaging $`Q_c`$ over the same permutations gives the uniform law on $`S_n`$. Both identities include degrees zero and one, where the word is uniform on a singleton. [Class-product law](../../lean/Conjectures/FerayWordClassMixture.lean) · [Parity law](../../lean/Conjectures/FerayWordParityMixture.lean).

## Finite bound and conditional limit

Write $`D_n`$ for the word’s total variation from uniform, using half the sum of absolute differences of atom probabilities. Let $`C(g)`$ count all cycles, including fixed points. For $`n\ge1`$ and $`\varepsilon\ge0`$, suppose $`d_{\mathrm{TV}}(P_c,Q_c)\le\varepsilon`$ whenever $`C(c^2)\le8\log_2 n`$ and $`C(c)\le4\log_2 n`$. The finite reduction gives

```math
D_n\le\varepsilon+\frac{n+1}{n^4}.
```

The exceptional representatives contribute at most their probability because the total variation of two probability laws is at most one. [Convexity for finite mixtures](../../lean/Conjectures/FerayWordMixtureVariation.lean) · [Finite reduction](../../lean/Conjectures/FerayWordMixingReduction.lean) · [Exceptional probability](FORMALIZATION.md#cycle-counts-and-the-exceptional-event).

`TypicalClassMixing` requires a single constant $`A\ge0`$ such that, for all sufficiently large $`n`$, every representative satisfying both cutoffs has class-product error at most $`A(\log n)^2/n`$. Here $`\log`$ is natural. Under this hypothesis, `wordTV_isBigO_of_class_mixing` proves $`D_n=O((\log n)^2/n)`$ and `tendsto_wordTV_of_class_mixing` proves $`D_n\to0`$. The character estimate establishing the hypothesis, the sharp leading term and the two limiting cycle laws remain outside this Lean development. [Limit module](../../lean/Conjectures/FerayWordMixingLimit.lean) · [Sharp asymptotic](SHARP-RATE.md) · [Tracking issue #585](https://github.com/1337isnot1337/solved-conjectures/issues/585).

## Independent review

Lean checked by reflexivity that the word masses and the entire `wordTV` function agree with the declarations in the posted Prove2Me definition. An independent exact-rational calculation tested all 533,418 ordered inputs through degree six, all 874 output atoms and all 8,904 pairs of an input conjugacy class and an output permutation. Direct word counts agreed with both the conditional and averaged formulas. In degree six the word’s total variation is $`97/720`$, below the mean conditional distance $`1297/6480`$. [Original mission definition](../../integrations/prove2me/Definitions/Def_Prove2MeConjugatePower.lean) · [Problem and mathematical audit](AUDIT.md).

## Verification

From the repository root, with the pinned Lean toolchain and Lake available, fetch the Mathlib imports and run the scoped verifier.

```sh
(cd lean && awk '$1 == "import" && $2 ~ /^Mathlib\./ {print $2}' Conjectures/Feray*.lean |
  sort -u | xargs lake exe cache get)
python3 scripts/verify_feray_word_fibers_candidate.py
```

The research and publication checkouts passed strict compilation under Lean 4.35.0. Both audits recorded 259 owned declarations, including 180 theorems and 92 private declarations, with 31 required theorem endpoints. The stock kernel replayed all 12 modules and the verifier recorded hashes for 96 compiled output files. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. The declaration inventory had SHA-256 `696b1aac689e29eaf2537958d1691a128da038d93fd7cad733dc3416cc24b155` in both runs. [Scoped verifier](../../scripts/verify_feray_word_fibers_candidate.py).
