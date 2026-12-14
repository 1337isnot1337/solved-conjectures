# Féray’s conjugate-power word-measure conjectures

**Complete Lean formalization.** Lean proves total-variation mixing for the exact word, the uniform limit for the marked cycle, the ranked Poisson–Dirichlet limit and the sharp leading term with a quadratic remainder. The proof bounds intermediate characters by counting marked subsets along cycles. [Theorems and proof](#unconditional-conclusions).

Existing entry: [proof, §1](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/feray-conjugate-power-word/PROOF.md); discovery #493; formalization #585. Session start 2026-11-24 18:59 UTC.

Valentin Féray's Problem 5 in [Oberwolfach Reports 2/2026, pp. 146–147](https://ems.press/content/serial-article-files/53596?nt=1#page=66) concerns the length of the cycle containing 1 divided by n, and the ranked normalized cycle-length list, for the word σ τ σ² τ² of two independent uniform permutations. The report also asks for total-variation mixing of this word. The repository proof establishes all three through the conditional class product, finite-group Plancherel and the Teyssier–Thévenin / Larsen–Shalev character estimates and Liebeck–Shalev Witten-zeta bound. Preserve the original proof credit and the scope and priority limits of [the audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/feray-conjugate-power-word/AUDIT.md). Not a new discovery; does not cover all primitive words.

[Lean source](../../lean/Conjectures/FerayConjugatePowerWordFibers.lean) uses a core representation of a permutation by a forward and inverse map with both inverse equations. The map (σ,τ) ↦ (στ,τ) is given with its inverse. The exact word identity σ τ σ² τ² = X² Y⁻¹ X Y is proved. For a fixed conjugacy class represented by c, the complete support of the two-output map is the product of the conjugacy classes of c² and c. Any two output pairs in that product have explicitly bijective fibers, with inverse maps checked. The counting module transports those bijections to Mathlib permutations.

## Finite conditional counts, 6 December 2026

Fix a permutation $`c`$ of $`n`$ letters. Choose two independent uniform permutations $`\sigma,\tau`$ and condition on $`X=\sigma\tau`$ lying in the class of $`c`$. For every $`a`$ in the class of $`c^2`$ and $`b`$ in the class of $`c`$, the number of conditioned inputs giving $`X^2=a`$ and $`\tau^{-1}X\tau=b`$, multiplied by the sizes of those two classes, equals the total number of conditioned inputs. Every pair in the product of the classes occurs. Multiplying the two factors in the displayed order gives Féray’s original word. These statements hold for every $`n`$, including zero. [Counting module](../../lean/Conjectures/FerayConjugatePowerWordCounting.lean)

In namespace `FerayConjugatePowerWord.Counting`, the endpoints are `conditional_joint_count`, `wordFiber_nonempty_iff` and `word_eq_factor_product`. The counting identity gives the product of the two uniform laws under the stated conditioning. At that step the estimates, sharp asymptotic and cycle limits remained in the written proof.

On 6 December 2026, the [two-module verifier](https://github.com/1337isnot1337/solved-conjectures/blob/89271a5ca5059f7c137d07e70962738eb124e83b/scripts/verify_feray_word_fibers_candidate.py) compiled both modules using Lean 4.35.0, checked the transitive axioms of all 144 owned declarations (including 48 private declarations and 91 theorems), and replayed both modules with the pinned stock kernel. The allowed axioms were `propext`, `Classical.choice` and `Quot.sound`. Reproduce with `python3 scripts/verify_feray_word_fibers_candidate.py` at revision `89271a5ca` using the pinned toolchain and Mathlib. An independent mathematical review compared the endpoints with §1 of the written proof and exhaustively checked the word identity, support and counts on all 15,018 ordered pairs through size five.

## Cycle counts and the exceptional event

Write $`C(g)`$ for the number of cycles of a permutation, including fixed points. The formal definition counts the classes of the relation of belonging to the same cycle. A subset is fixed by $`g`$ if and only if it is a union of these classes, and any two subsets of the same size lie in the same orbit of $`S_n`$. Burnside’s lemma for this action gives
```math
\sum_{g\in S_n} 2^{C(g)}=(n+1)n!.
```
This holds at every size, including zero. Dividing by the number of permutations gives the exponential moment in §3. [Fixed subsets](../../lean/Conjectures/FerayWordCycleFixedSubsets.lean) · [Subset orbits](../../lean/Conjectures/FerayWordSubsetOrbits.lean) · [Moment and tail](../../lean/Conjectures/FerayWordCycleTail.lean)

For $`n\ge1`$, choose a uniform ordered pair $`(\sigma,\tau)`$ and put $`X=\sigma\tau`$. Squaring splits each cycle into at most two, and conjugation preserves the count. The two-factor exceptional event therefore equals $`C(X)>4\log_2 n`$. Lean proves
```math
\Pr\!\left[C(X^2)>8\log_2 n \ \text{or}\ C(\tau^{-1}X\tau)>4\log_2 n\right]
   \le \frac{n+1}{n^4}.
```
The theorem uses the uniform probability on the original ordered pair. Multiplication of its two coordinates has the uniform law because each product has exactly $`n!`$ preimages. The finite cutoff is strict. At size 16 the identity attains equality and the strict event is empty. At size 17 the identity is the only strict exception. [Cycle bounds for the ordered factors](../../lean/Conjectures/FerayWordFactorCycles.lean) · [Original-input probability theorem](../../lean/Conjectures/FerayWordInputTail.lean)

Independent review matched the moment, the conditioning in §1 and the unconditional pair law in §3 to the written proof. Enumeration checked the cycle statistic and square bound for all 46,234 permutations through size eight and the original factors and product multiplicities on 15,018 ordered pairs through size five. The integer cycle-count recurrence checked the strict cutoff through size 32. The arbitrary-power word, character bounds, parity mixing, sharp rate and two cycle limits remain in the written proof.

The [seven-module verifier](https://github.com/1337isnot1337/solved-conjectures/blob/dfe02ac18b56b28db84782ebe39206b8db712391/scripts/verify_feray_word_fibers_candidate.py) compiled the seven source modules with Lean 4.35.0 and checked 18 public theorem endpoints. Its transitive axiom audit covered all 167 owned declarations, including 53 private declarations and 111 theorems. The stock kernel replayed the two modules imported by the conditional-counting root and the five modules imported by the original-input probability root, including the roots themselves. Only `propext`, `Classical.choice` and `Quot.sound` appeared. The declaration inventory SHA-256 is `47631ef32d81fd83630493a9d0142583da7122f84ea5dd07a88355ddbe21d931`. Run `python3 scripts/verify_feray_word_fibers_candidate.py` at revision `dfe02ac18` for this seven-module receipt.

## Reduction to mixing on typical conjugacy classes

For a permutation $`c\in S_n`$, let $`P_c`$ be the output law of the product of independent uniform elements of the classes of $`c^2`$ and $`c`$, in that order. Let $`Q_c`$ be the uniform law on permutations with the same sign as $`c`$. The law of the original word is the uniform average of $`P_c`$ over representatives $`c\in S_n`$. The identity follows by counting conditioned word fibers, so each conjugacy class receives weight equal to its size divided by $`n!`$. The uniform average of $`Q_c`$ is the uniform law on $`S_n`$. Both identities hold in degrees zero and one. [Word mixture](../../lean/Conjectures/FerayWordClassMixture.lean) · [Parity mixture](../../lean/Conjectures/FerayWordParityMixture.lean)

Write $`C`$ for the cycle count including fixed points. For $`n\ge 1`$ and $`\varepsilon\ge 0`$, suppose the total variation distance between $`P_c`$ and $`Q_c`$ is at most $`\varepsilon`$ whenever $`C(c^2)\le 8\log_2 n`$ and $`C(c)\le 4\log_2 n`$. Then Lean proves the bound
```math
d_{\mathrm{TV}}(\mathcal L(\sigma\tau\sigma^2\tau^2),\mathop{\mathrm{Unif}}(S_n))
 \le \varepsilon + \frac{n+1}{n^4}.
```
Total variation uses one half of the sum of the absolute atom differences. The estimate follows from convexity of this finite sum, the unit upper bound for distances on exceptional classes and the checked cycle tail. The definitions of word mass and total variation agree by definitional equality with the corresponding [Prove2Me mission definitions](https://github.com/1337isnot1337/solved-conjectures/blob/fdcadba9e2d3bb31449c6b0f34ab299ad7bcf964/integrations/prove2me/Definitions/Def_Prove2MeConjugatePower.lean#L7-L15). [Mixture inequality](../../lean/Conjectures/FerayWordMixtureVariation.lean) · [Finite reduction](../../lean/Conjectures/FerayWordMixingReduction.lean)

The proposition `TypicalClassMixing` requires one nonnegative constant to bound the distance between $`P_c`$ and $`Q_c`$ by that constant times $`(\log n)^2/n`$ on these classes for every sufficiently large $`n`$. Under this hypothesis, `wordTV_isBigO_of_class_mixing` gives the same order for the actual word and `tendsto_wordTV_of_class_mixing` gives convergence of its total variation to zero. The rate uses the natural logarithm. [Exact hypothesis, rate and limit](../../lean/Conjectures/FerayWordMixingLimit.lean)

An independent enumeration checked 533,418 ordered input pairs through degree six, including 8,904 pairs of input conjugacy class and output permutation. Exact arithmetic gave a word distance of $`97/720`$ in degree six. The spectral reduction below isolates the inputs to the class-product estimate in §2. At that step the sharp asymptotic and cycle limits remained in the written proof.

The [twelve-module verifier](https://github.com/1337isnot1337/solved-conjectures/blob/30cc802f5e38566af793518510afc3d76d5f4f40/scripts/verify_feray_word_fibers_candidate.py) built all twelve modules, checked 31 public endpoints and audited all 259 owned declarations, including 180 theorems and 92 private declarations. The pinned stock kernel replayed the entire twelve-module import closure of `FerayWordMixingLimit`. The audit used only `propext`, `Classical.choice` and `Quot.sound`. The declaration inventory SHA-256 is `696b1aac689e29eaf2537958d1691a128da038d93fd7cad733dc3416cc24b155`. The [research checkpoint](https://github.com/1337isnot1337/solved-conjectures/tree/30cc802f5e38566af793518510afc3d76d5f4f40) preserves that version.

## Character moments and the rate

The class average of an irreducible representation is its ordinary character value divided by its dimension, times the identity. Lean obtains this by conjugation, Schur’s lemma and trace. For independent uniform draws from the classes of $`g,h\in G`$, the resulting character expectation on their ordered product is $`\chi(g)\chi(h)/d_\chi`$. The identity is for the same atom counts that occur in the word proof. [Class scalar](../../lean/Conjectures/FerayWordCharacterClass.lean) · [Ordered product moment](../../lean/Conjectures/FerayWordCharacterMoment.lean).

Averaging the class-product moment over the uniform representative gives an exact formula for the original word in every degree. For $`X`$ uniform on $`S_n`$,

```math
\mathbf E\,\chi(W)=\frac{\mathbf E[\chi(X^2)\chi(X)]}{d_\chi}.
```

Lean also proves that the parity law has zero character moment for every irreducible of dimension greater than one. An irreducible on which all even permutations act trivially factors through the abelian sign quotient and has dimension one. Consequently the higher-dimensional moments of $`P_c-Q_c`$ equal those of $`P_c`$. [Word coefficient](../../lean/Conjectures/FerayWordCharacterMoment.lean) · [Parity coefficient](../../lean/Conjectures/FerayWordParityCharacter.lean) · [Centered class-product coefficient](../../lean/Conjectures/FerayWordCharacterTransfer.lean).

The initial transfer theorem derived the typical-class estimate from three stated inputs for an indexed family of irreducible complex representations. The first controls the squared discrepancy from the parity law by the squared nontrivial character moments. The second bounds ordinary characters uniformly in the permutation and the representation. The third bounds the sum of reciprocal dimensions by a constant times $`1/n`$. At that stage the family, the energy bound and the published character and dimension estimates remained inputs. Subsequent steps below treat the cycle limits and the leading term. [Finite spectrum and exponent calculation](../../lean/Conjectures/FerayWordSpectralEstimate.lean) · [Transfer for actual representations](../../lean/Conjectures/FerayWordCharacterTransfer.lean) · [Teyssier–Thévenin, Theorem 1.7 and Lemma 7.1](https://arxiv.org/html/2411.04347v4) · [Liebeck–Shalev, Theorem 1.1](https://www.ma.imperial.ac.uk/~mwl/fuchs.pdf#page=4).

Independent enumeration checked the spectral identity for all 43 pairs of classes of $`c^2,c`$ in degrees two through seven, covering 1,609,330 ordered draws and 84,502 atoms. Two independent Lean 4.35.0 builds passed strict compilation, the all-owned axiom check and stock kernel replay for 17 modules. Both recorded 317 declarations, including 228 theorems, 129 private declarations and 41 required endpoints. The inventory SHA-256 was `728db40359d4f83c8af98ae4e364f87da53c701c99648e131cf7022d095470b7`. The verifier records 20 source and toolchain hashes and 136 output hashes. Run `python3 scripts/verify_feray_word_fibers_candidate.py` with the pinned toolchain and Mathlib cache. [Verifier](../../scripts/verify_feray_word_fibers_candidate.py).

## Parity-coset energy, 14 December 2026

This step supplies the finite spectral input of the repository’s [mixing argument](https://github.com/1337isnot1337/solved-conjectures/blob/f99c18567acb7bf2cfb4543902eb248a999509b0/results/feray-conjugate-power-word/MIXING-REDUCTION.md). It concerns the same conditional word law and the same Problem 5 as #493 and #585. The target is the inequality needed for mixing, with no assumption of character completeness or of an energy bound.

[Character inversion](../../lean/Conjectures/FerayWordCharacterBasis.lean) indexes the irreducible characters by distinct functions. Orthogonality makes the index finite. To prove completeness, Lean shows that a central function with zero moments gives a central element of the group algebra acting by a scalar of trace zero on each simple left ideal. Maschke’s theorem makes these ideals span the group algebra. Applying the action to its identity recovers the zero function. Subtracting the character expansion and checking its moments now gives inversion.

For a real class function fixed by inversion, multiplying this expansion by the function and summing gives a sum of squares of complex moments. The triangle inequality bounds that sum by the sum of squared absolute values. This suffices for the energy inequality. Every permutation is conjugate to its inverse, so the difference of the two class laws meets both hypotheses.

[Parity cancellation](../../lean/Conjectures/FerayWordParityEnergy.lean) eliminates each one-dimensional character. Its values square to one, so it is trivial on three-cycles and therefore on the alternating group. It is constant on the common sign fiber of the two laws. For higher dimensions the [parity moment vanishes](../../lean/Conjectures/FerayWordParityCharacter.lean). Thus `parity_coset_energy` holds in every degree, including zero and one, with one index per distinct irreducible character of dimension greater than one.

The theorem `typicalClassMixing_of_character_growth_and_zeta` now takes just the uniform character estimate and the reciprocal-dimension sum. At that step the sharp asymptotic and both cycle limits still required formalization.

The [scoped verifier](../../scripts/verify_feray_word_fibers_candidate.py) passed on homelab with Lean 4.35.0. It compiled all 19 modules with warnings treated as errors and replayed their full local import closure with the stock kernel. The audit covered 361 owned declarations, including 259 theorems and 157 private declarations, and required 47 named theorem endpoints. Only `propext`, `Classical.choice` and `Quot.sound` occurred as transitive axioms. The verifier recorded 22 source and toolchain hashes and 152 compiled file hashes. The declaration inventory has SHA-256 `f89d1930bba8678f32f354064e19e3939d076453690543cc7a9d067e97014378`.

The earlier independent finite calculations support the energy formula. This Lean extension has had no separate independent review. The [temporary review policy](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applies to this checkpoint.

## The cycle containing the marked point

Féray’s [first conjecture](https://ems.press/content/serial-article-files/53596?nt=1#page=66) concerns the cycle containing 1. In the [posted definition](https://github.com/1337isnot1337/solved-conjectures/blob/a4c5d46d03db0f71d78aca8c6e64606e4f21783a/integrations/prove2me/Definitions/Def_Prove2MeConjugatePower.lean) the first letter is indexed by zero. Write $`N=n+1`$ for the degree, $`L`$ for the length of this cycle and $`F_N(x)`$ for the probability that $`L/N\le x`$ under the word law. With $`t=\min(1,\max(0,x))`$, Lean proves for every real $`x`$ and every $`N\ge 1`$ that

```math
\left\lvert F_N(x)-\frac{\lfloor Nt\rfloor}{N}\right\rvert\le D_N,
\qquad
\lvert F_N(x)-t\rvert\le D_N+\frac{1}{N}.
```

Here $`D_N`$ is the total-variation distance from the uniform permutation law. The finite bounds require no mixing estimate.

[Counting the marked cycle](../../lean/Conjectures/FerayWordMarkedCycle.lean) uses a bijection. Start with a permutation of the other $`n`$ letters. Either fix the marked point or insert it immediately before one of those letters. In the second case the new marked length is one plus the old length at that letter. Conjugation shows that all choices of the old mark give the same sum. Induction gives exactly $`n!`$ permutations for each possible marked length from 1 through $`N`$. Hence the uniform CDF is the grid value in the first inequality.

[Transferring the distribution](../../lean/Conjectures/FerayWordMarkedLimit.lean) uses the event that the length lies below or at the threshold. The difference of the two laws has total mass zero, so the discrepancy on the complement is its negative. Summing absolute differences preserves the factor of one half in total variation. Rounding the threshold to the grid costs at most $`1/N`$. This includes both endpoints and thresholds outside the unit interval.

The theorem `marked_cycle_uniform_of_wordTV` gives the [posted CDF limit](https://github.com/1337isnot1337/solved-conjectures/blob/a4c5d46d03db0f71d78aca8c6e64606e4f21783a/integrations/prove2me/missions/feray-conjugate-power-mixing/marked-cycle-uniform.lean) conditional on total-variation convergence. The theorem `marked_cycle_uniform_of_character_growth_and_zeta` obtains that limit from the same two estimates used for mixing. The ranked-cycle proof below uses the same mixing hypothesis.

Lean checked by reflexivity that the posted and local definitions of `cycleLength`, `wordMass`, `wordTV` and `markedCycleCDF` agree. A separate exact calculation evaluated the word on all 533,417 ordered input pairs in degrees one through six and checked the CDF at each jump and its left limit. In degree six the supremum error was $`1/6`$ and the bound was $`217/720`$. No separate independent review of this extension took place under the [temporary review policy](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264).

On 14 December 2026 the [twenty-one-module verifier](https://github.com/1337isnot1337/solved-conjectures/blob/5a5d4f03840670c204510a875acc5224ff44aac5/scripts/verify_feray_word_fibers_candidate.py) compiled all 21 modules with warnings treated as errors on homelab and replayed their full local import closure with the stock Lean 4.35.0 kernel. The audit covered 405 owned declarations, including 295 theorems and 176 private declarations. All 54 required theorem endpoints passed. The only transitive axioms were `propext`, `Classical.choice` and `Quot.sound`. The verifier recorded 24 source and toolchain hashes and 168 compiled file hashes. The declaration inventory has SHA-256 `f4f433570cd546362b66751f586409e58c41fc9d11b2ffd57b1659e7ffc52f56`.

## Ranked cycles and stick breaking

For degree $`N=n+1`$, divide the cycle lengths by $`N`$, sort them in decreasing order and pad with zeros. Denote this sequence by $`X_N`$. [Féray’s second conjecture](https://ems.press/content/serial-article-files/53596?nt=1#page=66) concerns the law of the whole sequence. For independent uniform $`U_i`$ on the unit interval, let $`W_i=U_i\prod_{j\lt i}(1-U_j)`$ and let $`W^\downarrow`$ denote the ranked pieces. The theorem `ranked_cycles_of_wordTV` proves the [posted limit](https://github.com/1337isnot1337/solved-conjectures/blob/5a5d4f03840670c204510a875acc5224ff44aac5/integrations/prove2me/missions/feray-conjugate-power-mixing/ranked-cycles-poisson-dirichlet.lean) for every bounded continuous real test on the product space $`\mathbb R^{\mathbb N}`$.

```math
D_N\longrightarrow 0
\quad\Longrightarrow\quad
\mathbb E_{\mathrm{word}} f(X_N)\longrightarrow
\mathbb E f(W^\downarrow).
```

**Exact finite law.** The [cycle profile](../../lean/Conjectures/FerayWordCycleProfile.lean) counts letters in cycles of each length. Under the uniform permutation law, the marked length is uniform from 1 through $`N`$. Given length $`j`$, the remaining profile has the law of a uniform permutation on $`N-j`$ letters. Lean proves this joint identity against arbitrary real tests by extending the [insertion argument](../../lean/Conjectures/FerayWordMarkedCycle.lean). Inserting the mark before a letter enlarges just that cycle. A fixed mark leaves the whole old permutation as the remainder.

The coupling uses the classical [uniform permutation construction of Arratia, Barbour and Tavaré, section 4](https://www.columbia.edu/cu/simontavare/STpapers-pdf/ABT06.pdf). Start with $`R_0=N`$ letters. At step $`i`$, remove $`J_i=\min(R_i,\lfloor R_i U_i\rfloor+1)`$ and put $`R_{i+1}=R_i-J_i`$. A zero remainder stays zero. Each positive remainder gives [equally likely cuts](../../lean/Conjectures/FerayWordDiscreteCuts.lean) by interval length. [Induction on the remainder](../../lean/Conjectures/FerayWordSampleLaw.lean) retains arbitrary conditions on earlier coordinates so that the next coordinate has the required uniform law. This proves the exact profile identity `cutProfile_law`.

To read [ranks from the profile](../../lean/Conjectures/FerayWordHistogram.lean), divide each positive length bin by its length to count cycles. For every positive threshold the count agrees with taking one least representative per cycle, sorting the resulting lengths and counting those above or at that threshold. [The finite identity](../../lean/Conjectures/FerayWordRankedCycles.lean) `uniformRankedTest_eq_grid` follows, including ties and zero padding.

**Passing to the limit.** For every sequence of unit interval coordinates, [the rounding estimate](../../lean/Conjectures/FerayWordRankedSticks.lean) gives

```math
W_i-\frac{i}{N}\le \frac{J_i}{N}\le W_i+\frac{1}{N}.
```

The upper bound holds uniformly in the piece index. For the lower bound at zero-based rank $`k`$, any positive threshold strictly below the limiting rank has a finite witness of $`k+1`$ indices. Their rounding errors vanish together. Nonnegativity covers a limiting rank of zero. This proves coordinatewise convergence, hence convergence in the product topology. The [grid integral](../../lean/Conjectures/FerayWordGridLimit.lean) uses only the first $`N`$ integer pieces, so its integrand is measurable. The independent product measure gives full mass to the unit cube. Dominated convergence proves the uniform permutation limit.

Finally, the [expectation bound](../../lean/Conjectures/FerayWordRankedTransfer.lean) for the word and uniform laws is $`2D_N\lVert f\rVert_\infty`$. Thus mixing suffices. The theorem `ranked_cycles_of_character_growth_and_zeta` substitutes the same two estimates as for the marked cycle. The uniform permutation limit is proved in Lean. The [unconditional proof](#unconditional-conclusions) below uses the smaller family of intermediate characters. The leading-term calculation below treats the stronger distance asymptotic separately.

Lean checked the eight [posted definitions](https://github.com/1337isnot1337/solved-conjectures/blob/5a5d4f03840670c204510a875acc5224ff44aac5/integrations/prove2me/Definitions/Def_Prove2MeConjugatePower.lean) by reflexivity and accepted both posted cycle conclusions with the mixing hypothesis. A separate exact check compared the ranked profiles of all 409,113 permutations in degrees one through nine against the recursion that chooses each positive cut with probability one divided by the remainder. All 96 profile probabilities agreed. This extension has had no separate independent review under the [temporary review policy](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264).

On 14 December 2026 the [twenty-nine-module verifier](https://github.com/1337isnot1337/solved-conjectures/blob/16e5397a18c223b8481947fa9752e9e603e82291/scripts/verify_feray_word_fibers_candidate.py) compiled all 29 modules with warnings treated as errors on homelab and replayed their full local import closure with the stock Lean 4.35.0 kernel. The audit covered 540 owned declarations, including 386 theorems and 226 private declarations. All 87 required theorem endpoints passed. The only transitive axioms were `propext`, `Classical.choice` and `Quot.sound`. The verifier recorded 32 source and toolchain hashes and 232 compiled file hashes. The declaration inventory has SHA-256 `1e33b5e30a565519ca6c0adcf6ec79090090187b477894de6e4ecaa5cc72aed0`.

## The leading term in total variation

Write $`F(g)`$ for the number of fixed points, $`\xi(g)=F(g)-1`$ and $`M=n!`$. For the word probability mass $`p_n`$ define the signed remainder and its sum of absolute values by

```math
r_n(g)=p_n(g)-\frac1M-\frac{\xi(g)}{M(n-1)},
\qquad L_n=\sum_{g\in S_n}\lvert r_n(g)\rvert .
```

The [finite comparison](../../lean/Conjectures/FerayWordSharpLeading.lean) holds for every $`n\ge2`$. With $`d_n`$ the number of derangements, Lean proves

```math
\left\lvert D_n-\frac{d_n}{M(n-1)}\right\rvert\le\frac{L_n}{2},
\qquad
\left\lvert D_n-\frac{e^{-1}}{n-1}\right\rvert\le\frac{L_n}{2}+\frac1{n^2}.
```

Thus `sharp_rate_of_residual` proves the [posted sharp conclusion](https://github.com/1337isnot1337/solved-conjectures/blob/16e5397a18c223b8481947fa9752e9e603e82291/integrations/prove2me/missions/feray-conjugate-power-mixing/mixing-rate.lean) if $`L_n\le K/n^2`$ eventually, with constant $`K/2+1`$. The next section derives this bound from two representation estimates. The [written supplement](https://github.com/1337isnot1337/solved-conjectures/blob/16e5397a18c223b8481947fa9752e9e603e82291/results/feray-conjugate-power-word/SHARP-RATE.md) handles rank two separately and controls the higher ranks on typical and exceptional classes.

**Why the fixed-point term appears.** For uniform $`X`$, the [profile calculation](../../lean/Conjectures/FerayWordProfileMoments.lean) weights a test by the number of letters in cycles of length $`t`$. Summing the marked-cycle identity over the mark gives the law of one forced cycle of length $`t`$ plus a uniform remainder, for $`1\le t\le n`$. In particular $`\xi`$ has mean zero and, for $`n\ge2`$, second moment one. The fixed points of $`X^2`$ are exactly the letters in cycles of length one or two. For $`n\ge3`$, removing a forced two-cycle leaves at least one letter and hence one expected fixed point. This gives $`\mathbb E[\xi(X^2)\xi(X)]=1`$.

The [character argument](../../lean/Conjectures/FerayWordStandardCharacter.lean) identifies $`\xi`$ among the ordinary irreducible characters without requiring a partition classification. Its pairing with any irreducible character is an integer. Indeed, the fixed-point count sums the indicators of point stabilizers. Averaging the character on each stabilizer computes a dimension of invariants. Subtracting the mean over the whole group gives a difference of two dimensions. Character inversion and the second moment show that the squared integer coefficients sum to one. There is exactly one nonzero coefficient, and the positive value at the identity forces its sign. The word character formula therefore gives the unconditional exact moment

```math
\mathbb E_{\mathrm{word}}[F]=1+\frac1{n-1}\qquad(n\ge3).
```

**Parity and the residual.** [Signed sums](../../lean/Conjectures/FerayWordSignedMoments.lean) vanish for any test inspecting only the images of a fixed set of letters with at least two letters outside it. Right multiplication by a transposition of two unused letters preserves the test and reverses the sign. Expanding the conditions $`X(i)=j`$, $`X(j)=i`$ and $`X(k)=k`$ uses at most three letters. Since the conditional product has the sign of $`X`$, the sign twist of the standard character has word expectation zero for $`n\ge5`$. In that range Lean proves that the remainder pairs to zero with each of the constant, sign, standard and sign-twisted standard characters.

**From the moment to the distance.** The only negative value of $`\xi`$ is $`-1`$, on derangements. Its mean is zero, so the sum of its absolute values is $`2d_n`$. The [derangement estimate](../../lean/Conjectures/FerayWordDerangementTerm.lean) uses Mathlib’s recurrence and the alternating-series bound to show $`\lvert d_n/M-e^{-1}\rvert\le1/(n+1)!`$. The reverse triangle inequality on each output mass now gives the comparisons above.

Lean accepted the posted conclusion with the displayed remainder hypothesis. A separate integer check composed the original word on all 25,935,016 ordered pairs in degrees two through seven. It checked the moments, the four cancellations in their stated ranges and the first distance inequality. In degree seven it found $`D_7=103/1260`$ and $`L_7=103/840`$. These finite checks establish no uniform tail estimate. There was no separate independent review of this Lean extension under the [temporary policy](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264).

On 14 December 2026 the [thirty-four-module verifier](https://github.com/1337isnot1337/solved-conjectures/blob/0bcd53e4486508e68ff5e97752ed413389d85ea4/scripts/verify_feray_word_fibers_candidate.py) compiled all 34 modules with warnings treated as errors on homelab and replayed their full local import closure with the stock Lean 4.35.0 kernel. The audit covered 671 owned declarations, including 492 theorems and 273 private declarations. All 122 required theorem endpoints passed. The only transitive axioms were `propext`, `Classical.choice` and `Quot.sound`. The verifier recorded 37 source and toolchain hashes and 272 compiled file hashes. The declaration inventory has SHA-256 `394648faf073236d7e1bff778246921b711d1fc6b7c3e379070e59313e711fcd`.

## Four conclusions from two estimates

The [higher-mode reduction](../../lean/Conjectures/FerayWordSharpEstimates.lean) proves the four [posted conclusions](https://github.com/1337isnot1337/solved-conjectures/tree/0bcd53e4486508e68ff5e97752ed413389d85ea4/integrations/prove2me/missions/feray-conjugate-power-mixing) under the same two hypotheses. In particular it derives the bound on $`L_n`$ used above. The proof treats the low characters before using a fixed exponent on all remaining characters.

**Inputs to this argument.** Write $`d_\chi=\chi(1)`$ for an irreducible character’s degree. Let $`\mathcal H_n`$ consist of the distinct ordinary irreducible characters of degree greater than one after excluding the standard character, its sign twist and the four quadratic functions below. The hypotheses `HigherCharacterGrowth` and `HigherDimensionEstimate` assert that some constants $`A,B`$ work for every sufficiently large $`n`$.

```math
\lvert\chi(g)\rvert\le d_\chi^{(\log C(g)+A)/\log n}
\quad(\chi\in\mathcal H_n,\ g\in S_n),
\qquad
Z_n=\sum_{\chi\in\mathcal H_n}d_\chi^{-2/3}\le\frac{B}{n^2}.
```

Here $`C(g)`$ counts all cycles. The first bound is the restriction of [Teyssier–Thévenin v4, Theorem 1.7](https://arxiv.org/html/2411.04347v4#S1.SS3). The second uses [Liebeck–Shalev, Proposition 2.5](https://doi.org/10.1112/S0024611504014935) as stated in [Teyssier–Thévenin v4, equations (6.2)–(6.3)](https://arxiv.org/html/2411.04347v4#S6.SS2) with $`k=3`$ and $`s=2/3`$. In the partition indexing, the shapes within two boxes of a row or column give the excluded characters. The cited set takes one side of transposition, so doubling its bound covers both orientations. Lean tests equality of character functions directly. The partition classification and its use to obtain this restricted dimension sum are part of the external input. This sum differs from the exponent-one sum used for the earlier mixing bound.

**Discarding exceptional representatives.** The [truncated law](../../lean/Conjectures/FerayWordTruncatedLaw.lean) retains the conditional product minus its parity target for $`C(c)\le4\log_2 n`$, with the original divisor $`n!`$. The sum of absolute values of the discarded mass is at most $`2(n+1)/n^4\le4/n^3`$ by the cycle moment. Subtract the standard contribution from the retained signed mass and call the result $`q`$. [Character inversion and Cauchy–Schwarz](../../lean/Conjectures/FerayWordTruncatedSpectrum.lean) give

```math
\sum_g\lvert q(g)\rvert\le
\sum_\chi\left\lvert\sum_g q(g)\chi(g)\right\rvert .
```

Linear characters cancel on each centered product. For the standard character and its sign twist, the corresponding moments of the untruncated remainder are zero. Their absolute values are bounded pointwise by $`n`$, so truncation costs at most $`4/n^2`$ per character.

**The quadratic terms.** Put $`F=F(g)`$ and $`P=F(g^2)`$. The [four functions](../../lean/Conjectures/FerayWordQuadraticModes.lean) are

```math
\frac{F^2-4F+P}{2},\qquad
\frac{F^2-2F+2-P}{2}
```

and their sign twists. Each matching character has degree at least $`n^2/4`$ when $`n\ge6`$. For a uniform representative $`c`$, let $`S`$ count letters in cycles of lengths one through four. For every integer $`p\ge0`$ and real $`a\ge0`$, [weighting each short bin](../../lean/Conjectures/FerayWordShortMoments.lean) gives $`\mathbb E(a+S)^p\le(a+4p)^p`$. In the induction step, each forced cycle adds at most four letters to the offset and leaves a uniform remainder. A bin longer than the permutation contributes zero.

Every fixed point of $`c`$, $`c^2`$ or $`c^4`$ lies in a cycle of length at most four. Thus $`\lvert\chi(c^2)\chi(c)\rvert\le(4+S)^4`$ for the four functions. Taking $`a=p=4`$ and dividing by the degree bounds each [truncated moment](../../lean/Conjectures/FerayWordLowModes.lean) by $`4\cdot20^4/n^2`$.

**The higher terms.** On the retained classes, both factors have at most $`8\log_2 n`$ cycles. The [growth calculation](../../lean/Conjectures/FerayWordHigherModes.lean) eventually bounds each character value by $`d_\chi^{1/6}`$. Dividing their product by the degree gives $`d_\chi^{-2/3}`$. Summing these bounds and restoring the discarded mass gives the [finite inequality](../../lean/Conjectures/FerayWordResidualBound.lean) whenever $`n\ge6`$ and the one-sixth bound holds,

```math
L_n\le \frac{12+16\cdot20^4}{n^2}+ Z_n .
```

The restricted dimension estimate therefore yields the quadratic error in `sharp_rate_of_higher_estimates`. That error and the leading term tend to zero, giving `wordTV_of_higher_estimates`. The two cycle transfers then give `marked_cycle_of_higher_estimates` and `ranked_cycles_of_higher_estimates`.

Lean matched all eight definitions by reflexivity and accepted each of the four posted conclusions with these two hypotheses. A separate exact calculation weighted all 9,277 cycle types in degrees six through 25 by their conjugacy class sizes. The 720 lower-triangular entries of the Gram matrices for the eight low functions agreed with the identity, and the fourth-moment and two-factor bounds held. These checks do not establish the asymptotic hypotheses. The Lean extension had no separate independent review under the [temporary policy](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264).

On 14 December 2026 the [forty-two-module verifier](https://github.com/1337isnot1337/solved-conjectures/blob/078d32142c911fff6eee0f56f453e3efbdea9790/scripts/verify_feray_word_fibers_candidate.py) compiled all 42 modules with warnings treated as errors on homelab and replayed their full local import closure with the stock Lean 4.35.0 kernel. The audit covered 797 owned declarations, including 579 theorems and 305 private declarations. All 165 required theorem endpoints passed. The only transitive axioms were `propext`, `Classical.choice` and `Quot.sound`. The verifier recorded 45 source and toolchain hashes and 336 compiled file hashes. The declaration inventory has SHA-256 `bde38e465acb380f2d4337b7d240d395ea6313a21e683cb4e64360b686064a1c`.

## Estimates only in intermediate dimensions

The [new reduction](../../lean/Conjectures/FerayWordMiddleDegrees.lean) proves a finite bound with no asymptotic input. It also narrows each of the two hypotheses above. Write $`d_\chi=\chi(1)`$ and set

```math
D_n=n^{6\log_2 n}\,n^2 .
```

For $`n\ge6`$, keep only irreducibles of degree strictly below $`D_n`$ for which neither the representation nor its sign twist has a nonzero vector fixed by the pointwise stabilizer of two distinct letters. Write $`\mathcal M_n`$ for this set. All choices of the pair give the same test.

**Which characters the stabilizer removes.** Let $`F`$ count fixed points, $`T`$ count letters in transpositions and $`\Gamma=F(F-1)`$. Then $`\Gamma`$ counts fixed ordered pairs of distinct letters. The number of invariant unordered pairs is $`U=(\Gamma+T)/2`$. [Double counting](../../lean/Conjectures/FerayWordPairStabilizers.lean) against any character and dividing by the group order gives the dimension of the invariants under the pointwise and setwise stabilizers respectively. Indeed distinct ordered pairs are conjugate under relabeling. On each stabilizer the average character equals the invariant dimension. The uniform means of $`\Gamma`$ and $`U`$ are both one.

The two quadratic functions above equal $`\theta=U-F`$ and $`\eta=\Gamma-U-F+1`$. This gives integral pairings, including after [twisting by sign](../../lean/Conjectures/FerayWordSignedCharacters.lean). The [profile recurrence](../../lean/Conjectures/FerayWordPairMoments.lean) gives the first four moments of $`F`$ as 1, 2, 5, 15. The means of $`T,T^2,FT,F^2T`$ are 1, 3, 1, 2. Thus each polynomial has squared norm one. By [character inversion](../../lean/Conjectures/FerayWordStandardCharacter.lean), the integral coefficients have sum of squares one. The positive value at the identity selects the positive sign. This proves [irreducibility](../../lean/Conjectures/FerayWordQuadraticCharacters.lean) directly. With $`\xi=F-1`$ we get

```math
\Gamma=1+2\xi+\theta+\eta .
```

The [exact multiplicity formula](../../lean/Conjectures/FerayWordPairMultiplicity.lean) therefore detects precisely the excluded characters in both orientations. This proves that $`\mathcal M_n`$ is exactly the portion of the earlier $`\mathcal H_n`$ below the cutoff. It requires no identification of partition labels.

**Bounding the full contribution above the cutoff.** First, [reality of the characters](../../lean/Conjectures/FerayWordCharacterReality.lean) follows by averaging $`\sum_h\chi(ah)\overline{\chi(h)}`$ over the conjugacy class of $`a`$. Each sum is real by the change of variable $`h\mapsto(ah)^{-1}`$, conjugacy invariance and invariance under inversion. Its class average is $`\chi(a)/d_\chi`$ times a positive sum of absolute squares. Apply inversion to the function counting permutations conjugating $`g`$ to a given output. Evaluating at $`g`$ gives the [column identity](../../lean/Conjectures/FerayWordColumnEnergy.lean)

```math
\sum_\chi \lvert\chi(g)\rvert^2
=\#\{t:tg=gt\}\le n^{C(g)} .
```

A commuting permutation is determined by its image on one representative per cycle. For a retained $`c`$, the cycle counts of $`c`$ and $`c^2`$ are at most $`4\log_2 n`$ and $`8\log_2 n`$. Cauchy–Schwarz on these two columns bounds the sum of absolute products by $`n^{6\log_2 n}`$. Division by $`D_n`$ shows that the [entire large-degree contribution](../../lean/Conjectures/FerayWordLargeDegrees.lean) is at most $`1/n^2`$, even before averaging over retained representatives. Together with the low-mode and exceptional bounds above, this proves

```math
L_n\le\frac{13+16\cdot20^4}{n^2}
+\sum_{\chi\in\mathcal M_n}
\left\lvert\sum_g q(g)\chi(g)\right\rvert .
```

**Inputs for the last reduction.** For all sufficiently large $`n`$, `middleSixth` bounds $`\lvert\chi(c)\rvert`$ and $`\lvert\chi(c^2)\rvert`$ by $`d_\chi^{1/6}`$ only for $`\chi\in\mathcal M_n`$ and retained $`c`$. The last sum is then at most the sum of $`d_\chi^{-2/3}`$ over $`\mathcal M_n`$. The hypothesis `MiddleDimensionEstimate B` bounds this smaller sum by $`B/n^2`$ eventually. The [support argument](#unconditional-conclusions) below proves both in Lean. With just these inputs `sharp_rate_of_middle_estimates`, `wordTV_of_middle_estimates`, `marked_cycle_of_middle_estimates` and `ranked_cycles_of_middle_estimates` match the posted conclusions. Lean checked the eight definitions by reflexivity.

The [exact small-degree check](../../scripts/check_feray_word_degrees.py) computes the character tables by removing rim hooks for degrees six through fourteen. It checks 489 column sums and 978 pair multiplicities by averaging over the subgroup fixing two letters. The asymptotic cutoff is above all the degrees in these examples, so the script tests the squared product bound on 40,985 nonempty prefixes sorted by decreasing dimension, including ties. These finite comparisons do not prove the two asymptotic hypotheses. This extension had no separate independent review under the [temporary policy](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264).

## Unconditional conclusions

The [conclusion module](../../lean/Conjectures/FerayWordConclusions.lean) proves all four statements for $`W=\sigma\tau\sigma^2\tau^2`$ with independent uniform inputs. Its namespace is `FerayConjugatePowerWord.Mixture`.

- `sharp_rate` gives constants $`C>0`$ and $`N\ge2`$ with

```math
\left\lvert d_{\mathrm{TV}}(\mathcal L(W),U_n)-\frac{e^{-1}}{n-1}\right\rvert
\le \frac{C}{n^2}\qquad(n\ge N).
```

- `total_variation_mixing` gives convergence in total variation to the uniform law $`U_n`$ on the symmetric group.
- `marked_cycle_uniform` gives the limiting CDF $`\min(1,\max(0,x))`$ at every real $`x`$ for the normalized length of the cycle containing the marked letter.
- `ranked_cycles_poisson_dirichlet` gives convergence of expectations against every bounded continuous test on the sequence space with its product topology. The limiting law is the decreasing rearrangement of uniform stick-breaking weights, the Poisson–Dirichlet law of parameter one.

The two cycle claims are [Féray’s numbered conjectures](https://ems.press/content/serial-article-files/53596?nt=1#page=66). The report also asks about mixing for this word. The rate is the [repository’s strengthening](https://github.com/1337isnot1337/solved-conjectures/blob/299d00201e75942205cbf4e1b60a7d1c760a2d33/results/feray-conjugate-power-word/SHARP-RATE.md). The proof is specific to this word. It makes no assertion about the proposed extension to arbitrary primitive words.

### How many letters must be marked?

For a character $`\chi`$ of degree $`d`$, let $`r`$ be the [least number of marks](../../lean/Conjectures/FerayWordMarkedSupport.lean) for which the pointwise stabilizer of a marked set $`A`$ fixes a nonzero vector in the representation or its sign twist. The middle characters have $`r\ge3`$. Two bounds will let us sum over them.

```math
2^{\lceil r/2\rceil}\le d\le n^r,\qquad
\binom nr\le(r+1)d\quad(2r\le n).
```

For the first lower bound, consider a nonzero subspace stable under the stabilizer of fewer than $`r`$ letters. A transposition outside those letters has both eigenspaces on this subspace. Otherwise all such transpositions act by the same scalar by conjugacy, giving an invariant vector in one orientation. Marking its two letters preserves both eigenspaces under the smaller group. [Iterate the split](../../lean/Conjectures/FerayWordSwapSplitting.lean) until at least $`r`$ letters are marked. For the [upper bound](../../lean/Conjectures/FerayWordSupportUpper.lean), translates of the fixed vector span the representation, and each translate is determined by the images of the marked letters.

Choose the orientation with the fixed vector $`v`$. [Normalize a linear functional](../../lean/Conjectures/FerayWordStabilizerCoefficient.lean) at a point of maximum absolute value on the orbit, then average over the stabilizer. This gives a bi-invariant coefficient $`\phi(g)=f(\rho(g)v)`$ with $`\phi(1)=1`$ and $`\lvert\phi\rvert\le1`$. Set $`m=\lvert gA\setminus A\rvert`$. Freeing a mark $`x`$ with $`gx
otin A`$ kills the invariant average by minimality. The resulting [exchange sum](../../lean/Conjectures/FerayWordMarkedExchange.lean) over swaps of $`x`$ with a letter outside the other marks has $`n-r+1-m`$ terms equal to $`\phi(g)`$. Each of the other $`m`$ terms has one fewer exit. [Induction](../../lean/Conjectures/FerayWordOverlapBound.lean) gives

```math
\lvert\phi(g)\rvert\le w(A,g),\qquad
w(A,g)=\binom{n-r}{m}^{-1}.
```

[Schur averaging](../../lean/Conjectures/FerayWordMarkedTrace.lean) gives mean $`1/d`$ for $`\phi(g)\phi(g^{-1})`$. The number of images with $`m`$ exits is $`\binom rm\binom{n-r}m`$. For $`2r\le n`$ their weighted contribution to the sum of squared bounds over images is at most one per exit count. [Averaging over images](../../lean/Conjectures/FerayWordSupportOrbit.lean) gives the binomial lower bound on the degree.

### Summing the reciprocal dimensions

Transport the marked set to one fixed set of size $`r`$. For each orientation the exchange recurrence [recovers every coefficient](../../lean/Conjectures/FerayWordSupportRestriction.lean) from restrictions to permutations preserving that set. There are at most $`r^r`$ possible maps of that set to itself. The tests for distinct characters are linearly independent since conjugate averaging gives nonzero multiples of the corresponding characters with the same twist. Thus [at most](../../lean/Conjectures/FerayWordSupportCount.lean) $`2r^r`$ characters have this support size.

Write $`L=\log_2 n`$. For a middle character the exponential lower bound and the degree cutoff give $`r\le16L^2`$. Hence [every fixed polynomial](../../lean/Conjectures/FerayWordMiddleSupport.lean) in $`r+8L+1`$ is eventually bounded by $`n`$, uniformly over these characters. In particular $`2r\le n`$ and $`(128r^5)^2\le n`$ eventually. The binomial bound gives $`n^r\le(4r)^r d`$. Cubing and using this last inequality gives the [weight estimate](../../lean/Conjectures/FerayWordSupportWeight.lean)

```math
2^r r^r n^2 d^{-2/3}\le31104 .
```

Indeed it suffices that $`(128r^5)^r n^6\le31104^3 n^{2r}`$. At $`r=3`$ this is equality. For $`r\ge4`$ the left side is at most $`n^{r/2+6}\le n^{2r}`$. The count at fixed $`r`$ gives a geometric bound. [Summing it](../../lean/Conjectures/FerayWordMiddleSum.lean) proves `middle_dimension_estimate` with

```math
\sum_{\chi\in\mathcal M_n}d_\chi^{-2/3}\le\frac{124416}{n^2}
```

for all sufficiently large $`n`$.

### Counting exits along cycles

The same [conjugate average](../../lean/Conjectures/FerayWordConjugateOverlap.lean) over translates of $`A`$ gives

```math
\binom nr\lvert\chi(g)\rvert\le d\sum_{\lvert B\rvert=r} w(B,g).
```

For an $`r`$-set $`B`$, record the $`m`$ letters of $`B`$ whose images leave $`B`$. Also choose one representative of every cycle of $`g`$. From any letter of $`B`$, the [first visit](../../lean/Conjectures/FerayWordMarkedRuns.lean) to an exit or a cycle representative occurs in fewer than $`r`$ steps. The visited letters up to that point are distinct and in $`B`$. Thus, given the exits, all marks are among at most $`r(m+C(g))`$ predecessors, including the recorded letters themselves. This [bounds the number of sets](../../lean/Conjectures/FerayWordRunCount.lean) by $`n^m[r(m+C(g))]^r`$.

Put $`P=r+C(g)+1`$. For $`4r\le n`$, the inequality $`n^m\le(2r)^r\binom{n-r}m`$ cancels the cost of choosing exit labels against the weight. [Summing over exits](../../lean/Conjectures/FerayWordExitWeights.lean) and using $`r+1\le2^r`$ bounds the sum of weights by $`(4P^3)^r`$. Since $`d\le n^r\le(2r)^r\binom nr`$, this gives the [character bound](../../lean/Conjectures/FerayWordSupportCharacter.lean)

```math
\lvert\chi(g)\rvert\le(8P^4)^r .
```

For a retained permutation and its square, $`C(g)\le8L`$. Eventually $`4\cdot8^6 P^{25}\le n`$, so $`(8P^4)^6(4r)\le n`$. Raising to the power $`r`$ and using $`n^r\le(4r)^r d`$ proves the [sixth-root estimate](../../lean/Conjectures/FerayWordSupportSixth.lean) for both permutations. This proves `middle_sixth_eventually`. The proof uses neither a classification of the irreducible characters nor a general character or zeta estimate as an assumption.

**Checks and scope.** The [finite check](../../scripts/check_feray_word_degrees.py) computes the first nonzero stabilizer average in either orientation in degrees six through fourteen. It checks the support bounds, enumerates 3,535,936 subsets over class representatives and verifies 40,985 character inequalities using exact arithmetic. The asymptotic conclusions come from the Lean proofs. This formalization of the existing result had no separate independent review under the [temporary review policy](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264).

On 14 December 2026 the [scoped verifier](../../scripts/verify_feray_word_fibers_candidate.py) compiled all 74 modules with warnings treated as errors on homelab and replayed their full local import closure with the stock Lean 4.35.0 kernel. The audit covered 1240 owned declarations, including 889 theorems and 496 private declarations. All 277 required theorem endpoints passed. The only transitive axioms were `propext`, `Classical.choice` and `Quot.sound`. The verifier recorded 77 source and toolchain hashes and 592 compiled file hashes. The declaration inventory has SHA-256 `011e150c29ded2dd3a5cd4296da59fed7ffe55dda773e7b510823e22260e1054`.

### Earlier fifty-one-module verification

On 14 December 2026 the [fifty-one-module verifier](https://github.com/1337isnot1337/solved-conjectures/blob/299d00201e75942205cbf4e1b60a7d1c760a2d33/scripts/verify_feray_word_fibers_candidate.py) compiled all 51 modules with warnings treated as errors on homelab and replayed their full local import closure with the stock Lean 4.35.0 kernel. The audit covered 990 owned declarations, including 727 theorems and 389 private declarations. All 204 required theorem endpoints passed. The only transitive axioms were `propext`, `Classical.choice` and `Quot.sound`. The verifier recorded 54 source and toolchain hashes and 408 compiled file hashes. The declaration inventory has SHA-256 `db07f86a11cde9c1eac8e74d0b32020dba985ca1a017729ce51f0adc6a6d7d07`.

## Verification

The original fiber-module receipt from 24 November follows.

Pinned Lean 4.35.0, strict compilation, transitive axiom audit of the listed theorem endpoints and bijection definitions, and stock leanchecker passed. No Mathlib imports in this module. Mathlib filename search at the pinned revision yielded no conjecture-specific word-measure module; general permutation and representation theory should be reused where available. Repository-wide package checks are still outstanding.

```text
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
765495e3450e7956fe70768eb4ac7773363d3930447169bb40e92fb177bc5251  Conjectures/FerayConjugatePowerWordFibers.lean
STRICT COMPILE PASSED
'FerayConjugatePowerWord.Permutation.ext' depends on axioms: [Quot.sound]
'FerayConjugatePowerWord.Permutation.one_forward' does not depend on any axioms
'FerayConjugatePowerWord.Permutation.one_backward' does not depend on any axioms
'FerayConjugatePowerWord.Permutation.mul_forward' depends on axioms: [propext]
'FerayConjugatePowerWord.Permutation.mul_backward' depends on axioms: [propext]
'FerayConjugatePowerWord.Permutation.inv_forward' does not depend on any axioms
'FerayConjugatePowerWord.Permutation.inv_backward' does not depend on any axioms
'FerayConjugatePowerWord.Permutation.conj_one' depends on axioms: [propext, Quot.sound]
'FerayConjugatePowerWord.Permutation.conj_comp' depends on axioms: [propext, Quot.sound]
'FerayConjugatePowerWord.Permutation.conj_inverse' depends on axioms: [propext, Quot.sound]
'FerayConjugatePowerWord.Permutation.conj_inverse'' depends on axioms: [propext, Quot.sound]
'FerayConjugatePowerWord.Permutation.square_conj' depends on axioms: [propext, Quot.sound]
'FerayConjugatePowerWord.Permutation.conj_two_changes' depends on axioms: [propext, Quot.sound]
'FerayConjugatePowerWord.Permutation.word_change' depends on axioms: [propext, Quot.sound]
'FerayConjugatePowerWord.changeGenerators' depends on axioms: [propext, Quot.sound]
'FerayConjugatePowerWord.class_preserved' depends on axioms: [propext, Quot.sound]
'FerayConjugatePowerWord.fiberForward' depends on axioms: [propext, Quot.sound]
'FerayConjugatePowerWord.fiberBackward' depends on axioms: [propext, Quot.sound]
'FerayConjugatePowerWord.fiberBijection' depends on axioms: [propext, Quot.sound]
'FerayConjugatePowerWord.fibers_equinumerous' depends on axioms: [propext, Quot.sound]
'FerayConjugatePowerWord.fiber_nonempty' depends on axioms: [propext, Quot.sound]
'FerayConjugatePowerWord.fiber_support' depends on axioms: [propext, Quot.sound]
KERNEL REPLAY PASSED
```

No catalogue or completed-result count change.
