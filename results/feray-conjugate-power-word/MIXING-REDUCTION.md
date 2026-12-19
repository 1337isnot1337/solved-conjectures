# Féray’s cycle limits and sharp mixing rate in Lean

For independent uniform permutations $`\sigma,\tau\in S_n`$, let $`W=\sigma\tau\sigma^2\tau^2`$. Lean identifies the finite word law in every degree. Lean proves the [sharp total-variation estimate, mixing and both cycle limits](#unconditional-conclusions). The final argument supplies the two estimates needed in intermediate dimensions. It also computes the exact class-product character moment and bounds the error in the distribution of the marked cycle at every positive degree. [Written proof](PROOF.md#2-mixing-two-classes-with-few-cycles) · [Lean conclusions](../../lean/Conjectures/FerayWordConclusions.lean).

## Probability laws

For $`c\in S_n`$, let $`P_c`$ be the law of the ordered product of independent uniform draws from the conjugacy classes of $`c^2`$ and $`c`$. Let $`Q_c`$ be uniform on the permutations with the sign of $`c`$. Every output of the class product has the sign of $`c`$ because a square is even. The class-product law is the conditional word law given that $`\sigma\tau`$ has the class of $`c`$. Averaging $`P_c`$ over all permutations $`c`$ gives the unconditional word law. Each class receives weight equal to its size divided by $`n!`$. Averaging $`Q_c`$ over the same permutations gives the uniform law on $`S_n`$. Both identities include degrees zero and one, where the word is uniform on a singleton. [Class-product law](../../lean/Conjectures/FerayWordClassMixture.lean) · [Parity law](../../lean/Conjectures/FerayWordParityMixture.lean).

## Finite bound and conditional limit

Write $`D_n`$ for the word’s total variation from uniform, using half the sum of absolute differences of atom probabilities. Let $`C(g)`$ count all cycles, including fixed points. For $`n\ge1`$ and $`\varepsilon\ge0`$, suppose $`d_{\mathrm{TV}}(P_c,Q_c)\le\varepsilon`$ whenever $`C(c^2)\le8\log_2 n`$ and $`C(c)\le4\log_2 n`$. The finite reduction gives

```math
D_n\le\varepsilon+\frac{n+1}{n^4}.
```

The exceptional representatives contribute at most their probability because the total variation of two probability laws is at most one. [Convexity for finite mixtures](../../lean/Conjectures/FerayWordMixtureVariation.lean) · [Finite reduction](../../lean/Conjectures/FerayWordMixingReduction.lean) · [Exceptional probability](FORMALIZATION.md#cycle-counts-and-the-exceptional-event).

`TypicalClassMixing` requires a single constant $`M\ge0`$ such that, for all sufficiently large $`n`$, every representative satisfying both cutoffs has class-product error at most $`M(\log n)^2/n`$. Here $`\log`$ is natural. Under this hypothesis, `wordTV_isBigO_of_class_mixing` proves $`D_n=O((\log n)^2/n)`$ and `tendsto_wordTV_of_class_mixing` proves $`D_n\to0`$. The character calculation below proves this hypothesis from the two estimates below. Lean derives both cycle limits from this convergence. The [sharp argument](#four-conclusions-from-two-estimates) below uses a different restricted dimension sum and gives all four conclusions under the same two hypotheses. [Limit module](../../lean/Conjectures/FerayWordMixingLimit.lean) · [Sharp asymptotic](SHARP-RATE.md) · [Tracking issue #585](https://github.com/1337isnot1337/solved-conjectures/issues/585).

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

## An earlier conditional route to mixing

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

The square root gives a single constant for every representative satisfying the cutoffs. The finite mixture bound then yields $`D_n=O((\log n)^2/n)`$ and $`D_n\to0`$. This route uses two general estimates. The [proof below](#unconditional-conclusions) uses narrower bounds proved within the project. [Estimate for the character sum](../../lean/Conjectures/FerayWordSpectralEstimate.lean) · [Transfer for actual representations](../../lean/Conjectures/FerayWordCharacterTransfer.lean).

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

The two cycle claims are [Féray’s numbered conjectures](https://ems.press/content/serial-article-files/53596?nt=1#page=66). The report also asks about mixing for this word. The rate is the [repository’s strengthening](SHARP-RATE.md). The proof is specific to this word. It makes no assertion about the proposed extension to arbitrary primitive words.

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
python3 scripts/check_feray_word_statements.py
python3 scripts/check_feray_word_degrees.py
```

On 14 December 2026 the [scoped verifier](../../scripts/verify_feray_word_fibers_candidate.py) compiled all 74 modules with warnings treated as errors on homelab and replayed their full local import closure with the stock Lean 4.35.0 kernel. The audit covered 1240 owned declarations, including 889 theorems and 496 private declarations. All 277 required theorem endpoints passed. The only transitive axioms were `propext`, `Classical.choice` and `Quot.sound`. The verifier recorded 77 source and toolchain hashes and 592 compiled file hashes. The declaration inventory has SHA-256 `011e150c29ded2dd3a5cd4296da59fed7ffe55dda773e7b510823e22260e1054`. [Research checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/29384dbda2961f9e5334766a55f6216892c610f3).

The [statement check](../../scripts/check_feray_word_statements.py) imports the checked conclusion module in place of the umbrella Mathlib import. In the repository toolchain it checks the word and eight definitions by reflexivity and fills the four [posted statements](../../integrations/prove2me/missions/feray-conjugate-power-mixing/) with the corresponding proof terms. This does not certify the separate Prove2Me toolchain or report an external submission.

### Earlier fifty-one-module verification

On 14 December 2026 the [fifty-one-module verifier](https://github.com/1337isnot1337/solved-conjectures/blob/299d00201e75942205cbf4e1b60a7d1c760a2d33/scripts/verify_feray_word_fibers_candidate.py) compiled all 51 modules with warnings treated as errors on homelab and replayed their full local import closure with the stock Lean 4.35.0 kernel. The audit covered 990 owned declarations, including 727 theorems and 389 private declarations. All 204 required theorem endpoints passed. The only transitive axioms were `propext`, `Classical.choice` and `Quot.sound`. The verifier recorded 54 source and toolchain hashes and 408 compiled file hashes. The declaration inventory has SHA-256 `db07f86a11cde9c1eac8e74d0b32020dba985ca1a017729ce51f0adc6a6d7d07`. [Research checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/79c12ff71aebd65c6a0053a17ec2561fbeff8267).

### Earlier forty-two-module verification

On 14 December 2026 the [forty-two-module verifier](https://github.com/1337isnot1337/solved-conjectures/blob/078d32142c911fff6eee0f56f453e3efbdea9790/scripts/verify_feray_word_fibers_candidate.py) compiled all 42 modules with warnings treated as errors on homelab and replayed their full local import closure with the stock Lean 4.35.0 kernel. The audit covered 797 owned declarations, including 579 theorems and 305 private declarations. All 165 required theorem endpoints passed. The only transitive axioms were `propext`, `Classical.choice` and `Quot.sound`. The verifier recorded 45 source and toolchain hashes and 336 compiled file hashes. The declaration inventory has SHA-256 `bde38e465acb380f2d4337b7d240d395ea6313a21e683cb4e64360b686064a1c`. [Research checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/48a2cc96feb3a8e8eb3e2a59afcd1d52fa7826a0).

### Earlier thirty-four-module verification

On 14 December 2026 the [thirty-four-module verifier](https://github.com/1337isnot1337/solved-conjectures/blob/0bcd53e4486508e68ff5e97752ed413389d85ea4/scripts/verify_feray_word_fibers_candidate.py) compiled all 34 modules with warnings treated as errors on homelab and replayed their full local import closure with the stock Lean 4.35.0 kernel. The audit covered 671 owned declarations, including 492 theorems and 273 private declarations. All 122 required theorem endpoints passed. The only transitive axioms were `propext`, `Classical.choice` and `Quot.sound`. The verifier recorded 37 source and toolchain hashes and 272 compiled file hashes. The declaration inventory has SHA-256 `394648faf073236d7e1bff778246921b711d1fc6b7c3e379070e59313e711fcd`. [Research checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/6112e14da1377046270b375be8e29b5f2dcd7d20).

### Earlier twenty-nine-module verification

On 14 December 2026 the [twenty-nine-module verifier](https://github.com/1337isnot1337/solved-conjectures/blob/16e5397a18c223b8481947fa9752e9e603e82291/scripts/verify_feray_word_fibers_candidate.py) compiled all 29 modules with warnings treated as errors on homelab and replayed their full local import closure with the stock Lean 4.35.0 kernel. The audit covered 540 owned declarations, including 386 theorems and 226 private declarations. All 87 required theorem endpoints passed. The only transitive axioms were `propext`, `Classical.choice` and `Quot.sound`. The verifier recorded 32 source and toolchain hashes and 232 compiled file hashes. The declaration inventory has SHA-256 `1e33b5e30a565519ca6c0adcf6ec79090090187b477894de6e4ecaa5cc72aed0`. [Research checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/813a2db9edfe19fd3083bd62d0aa6f93d3469c9c).

### Earlier twenty-one-module verification

On 14 December 2026 the [twenty-one-module verifier](https://github.com/1337isnot1337/solved-conjectures/blob/5a5d4f03840670c204510a875acc5224ff44aac5/scripts/verify_feray_word_fibers_candidate.py) compiled all 21 modules with warnings treated as errors on homelab and replayed their full local import closure with the stock Lean 4.35.0 kernel. The audit covered 405 owned declarations, including 295 theorems and 176 private declarations. All 54 required theorem endpoints passed. The only transitive axioms were `propext`, `Classical.choice` and `Quot.sound`. The verifier recorded 24 source and toolchain hashes and 168 compiled file hashes. The declaration inventory has SHA-256 `f4f433570cd546362b66751f586409e58c41fc9d11b2ffd57b1659e7ffc52f56`. [Research checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/28ea2b1bae21906f025760d912cc85c15d959ad4).

### Earlier nineteen-module verification

The [nineteen-module verifier](https://github.com/1337isnot1337/solved-conjectures/blob/a4c5d46d03db0f71d78aca8c6e64606e4f21783a/scripts/verify_feray_word_fibers_candidate.py) passed on homelab with Lean 4.35.0. It compiled all 19 modules with warnings treated as errors and replayed their full local import closure with the stock kernel. The audit covered 361 owned declarations, including 259 theorems and 157 private declarations, and required 47 named theorem endpoints. Only `propext`, `Classical.choice` and `Quot.sound` occurred as transitive axioms. The verifier recorded 22 source and toolchain hashes and 152 compiled file hashes. The declaration inventory has SHA-256 `f89d1930bba8678f32f354064e19e3939d076453690543cc7a9d067e97014378`. [Research checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/95ae2acd36d422efe83c7f7fc4c0c558ac20210c).

### Earlier seventeen-module verification

The research and publication checkouts passed strict compilation under Lean 4.35.0 and stock-kernel replay of all 17 modules. Each scoped run audited 317 owned declarations, including 228 theorems and 129 private declarations, and checked 41 named theorem endpoints. Each verified 20 source or toolchain file hashes and 136 compiled output hashes. The only transitive axioms were `propext`, `Classical.choice` and `Quot.sound`. Both declaration inventories had SHA-256 `728db40359d4f83c8af98ae4e364f87da53c701c99648e131cf7022d095470b7`. [Seventeen-module verifier](https://github.com/1337isnot1337/solved-conjectures/blob/f99c18567acb7bf2cfb4543902eb248a999509b0/scripts/verify_feray_word_fibers_candidate.py).

### Earlier twelve-module verification

At commit `688df1e07`, the research and publication checkouts passed strict compilation under Lean 4.35.0. Both audits recorded 259 owned declarations, including 180 theorems and 92 private declarations, with 31 required theorem endpoints. The stock kernel replayed all 12 modules and the verifier recorded hashes for 96 compiled output files. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. The declaration inventory had SHA-256 `696b1aac689e29eaf2537958d1691a128da038d93fd7cad733dc3416cc24b155` in both runs. [Twelve-module verifier](https://github.com/1337isnot1337/solved-conjectures/blob/688df1e07ccac57740c23805c43dac037c53e44a/scripts/verify_feray_word_fibers_candidate.py) · [Archived theorem and verification instructions](https://github.com/1337isnot1337/solved-conjectures/blob/688df1e07ccac57740c23805c43dac037c53e44a/results/feray-conjugate-power-word/MIXING-REDUCTION.md).
