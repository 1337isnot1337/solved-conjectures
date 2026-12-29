# Lean verification receipts for the status table

These entries preserve the full verification notes from the [26 December 2026 report](https://github.com/1337isnot1337/solved-conjectures/blob/1746e9a84cbafdf6c4e13ed7b2965f11ed301bef/docs/lean-status.md). The [current table](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/lean-status.md) records each result’s status. References to pending checks describe the original checkpoint.

## Receipt 1

**Babson–Steingrímsson’s higher-degree integrality question**

For every integer $`j\ge4`$ the mean eventually has degree exactly $`j`$. The statistic has a nonnegative half-integral expression and no nonnegative integral expression at the cutoff $`7j-2`$. [@queelius](https://prove2.me/submissions/c12b7c47-3216-42fa-9337-02a1afb9bacb) formalized [NSXSHINOBI’s construction with Codex](https://github.com/1337isnot1337/solved-conjectures/pull/1268). [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/live/babson-steingrimsson-integrality.lean) · [Scope and credits](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/babson-steingrimsson-integrality/FORMALIZATION.md#every-mean-degree-above-three)

## Receipt 2

**Alon–Bucić–Sudakov’s fixed-power conjecture for locally Ramsey graphs**

Lean proves the [lower bound and both negative answers](../lean/Conjectures/LocRamLower.lean), the [upper coefficient $`65/24`$ and the order of the global homogeneous sets](../lean/Conjectures/LocRamUpper.lean). The lower bound rests on [Methuku’s proof](https://github.com/methuku-git-hub/locally-ramsey-lean/blob/8b73c26e8647dc9347a6f5165e4deb59e7c8128d/Consequences.lean#L38-L54) of a stronger estimate, ported with credit. The [argument written here](../results/erdos-805-local-ramsey/LOWER.md) is different and is not formalized. [Scope](../results/erdos-805-local-ramsey/README.md#verification)

## Receipt 3

**Erdős’s nine-color critical graph conjecture**

For every k at least seven, all sufficiently large orders admit edge-critical graphs with the stated quadratic lower coefficient and an explicit error of order three halves. At nine colors this gives 2/5 and disproves the predicted limit 1/3. A separate sequence realizes the coefficient with every proper subgraph colorable in fewer colors. The [later upper bound reported by Nistal](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-917-critical-graphs/REVIEW.md#comparison-with-later-work) and the six-color problem lie outside this proof. [Proof](../lean/Conjectures/Erdos917Critical.lean) · [Details](verification/shared-lean-20261218.md#erdos917critical)

## Receipt 4

**Kempton–Zaitzeff–Muthuprakash’s normalized Nordhaus–Gaddum conjecture**

`NormalizedNordhausGaddum.normalized_nordhaus_gaddum` proves the [theorem](../results/normalized-nordhaus-gaddum/README.md): there is a constant $`c>0`$ such that every simple graph on $`n\ge3`$ vertices satisfies $`\lambda_2(\mathcal L(G))+\lambda_2(\mathcal L(\overline G))\le2-c/\sqrt n`$. The normalized Laplacian and its second-smallest eigenvalue are defined from Mathlib’s Hermitian spectrum. Sharpness of the rate is not formalized. [Scope](../results/normalized-nordhaus-gaddum/FORMALIZATION.md)

## Receipt 5

**Wang–Yang's Fuss–Narayana conjecture**

All six matrices of Conjecture 4.1 for every integer parameter `m ≥ 2` and every finite minor: TN for `[B(n, k)]`, `[A(n, k)]`, `[B(n, n - k)]`, `[A(n, n - k)]`, and STP for `[B(n + k, k)]`, `[A(n + k, k)]`, including self-contained Lean proofs of Krattenthaler Lemma 3, Cauchy–Binet, and Galvin–Pacurar Theorem 1.2. Five-module strict build, 322-declaration all-owned axiom audit (270 theorems), and stock-kernel replay passed. [Lean scope and receipt](../results/wang-yang-fuss-narayana/FORMALIZATION.md).

## Receipt 6

**Hartke–Stolee–West–Yancey matching-excess conjecture**

Original Conjecture 9.15 for actual finite simple graphs, with exact extremal stabilization and quantitative bounds for both constants and tail minima. All 22 strict sources, the all-owned/private audit and exact stock replay passed. [Scope](../results/hartke-stolee-west-yancey-matching-excess/FORMALIZATION.md) · [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-hartke-matching-excess-complete-20261124-162051/receipt.json).

## Receipt 7

**Guy’s Sylver Coinage Question 11**

`SylverCoinageGrundyFour.every_nat_is_grundy_of_option_of_four` proves the [coverage theorem](../results/sylver-coinage-grundy-four/README.md) with no hypotheses: every natural number is the Grundy value of a position one move after 4. `omega_add_one_le_grundy_four` gives $`G(\{4\})\ge\omega+1`$. The game, its well-foundedness and ordinal Grundy values are defined in the module. The finite-state certificates and the open upper bound are separate and not formalized. [Scope](../results/sylver-coinage-grundy-four/FORMALIZATION.md)

## Receipt 8

**Prescribed dice tournaments and recurring ties**

`JeffriesDiceTournaments.exists_dice_sign_pattern` proves the [finite construction](../results/jeffries-dice-tournaments/proof.md) with no hypotheses: every antisymmetric prescription of wins and ties at roll counts 1 through $`m`$ is realized by fair dice with positive integer labels. `exists_dice_exact_margins` realizes every sufficiently small antisymmetric array of rational margins exactly. `JeffriesDiceTournaments.Ties.jeffries_dice_ties` proves the [recurrence theorem](../results/jeffries-dice-tournaments/ties.md): infinitely many ties of a finitely supported integer law force symmetry and a tie at every roll count. The passage from two dice to their difference law and the eventual sign on each residue class are not formalized. [Scope](../results/jeffries-dice-tournaments/FORMALIZATION.md)

## Receipt 9

**Brown–Cameron’s independence-root sector and stability problems**

`BrownCameronStability.brown_cameron_stability` proves the [theorem](../results/brown-cameron-stability/PROOF.md) using only the standard axioms. For every fixed $`0\lt p\lt1`$ the limsup over $`n`$ of the probability that the independence polynomial of $`G(n,p)`$ has a root with positive real part is at least $`1-e^{-(1-p)^2}`$. The limsup of the probability that its coefficients are not log-concave is at least $`1-e^{-(1-p)}`$. The root obstruction, second-moment concentration and avoidance estimate are all proved. [Scope](../results/brown-cameron-stability/FORMALIZATION.md)

## Receipt 10

**Gawron–Miska–Ulas’s Thue–Morse sign-density conjecture**

Stabilized coefficients of the actual infinite formal product, nonvanishing, signed-block identities, both cardinality bounds for every finite prefix, infinitude and nonzero lower density. Strict compilation, all-owned audit (250 declarations, 212 theorems, 119 private declarations), and independent replay of all three modules passed. The stronger exact-density theorem is separate. [Scope and receipt](../results/gawron-miska-ulas-thue-morse-sign-density/LEAN.md).

## Receipt 11

**Steinerberger’s quantitative Feldheim-tail conjecture**

The actual absolutely continuous unbounded nonnegative law violates both proposed ratio bounds for every positive threshold, with its actual expectation and median. All four modules passed strict compilation, the audit of 103 owned declarations (92 theorems), and stock-kernel replay. The smoothing, all-parameter, strict log-concavity, and rate supplements remain unformalized. [Scope and receipt](../results/steinerberger-feldheim-tail/LEAN-AUDIT.md).

## Receipt 12

**Abreu–Brondani–de Lima–Oliveira’s adjacency Nordhaus–Gaddum conjecture**

`AbreuBrondaniAdjacencyNG.lambda2_add_lambda2_compl_le` proves the [conjectured bound](../results/abreu-brondani-adjacency-nordhaus-gaddum/README.md) $`\lambda_2(G)+\lambda_2(\overline G)\le-1+\sqrt{n^2/2-n+1}`$ for every simple graph on $`n\ge2`$ vertices, and `AbreuBrondaniEqualityCase.equality_iff` proves that equality holds only for the balanced four-block path. The sharp Seidel spread bound and its attainment at every order are proved too. [Scope](../results/abreu-brondani-adjacency-nordhaus-gaddum/FORMALIZATION.md)

## Receipt 13

**Erdős’s one-third pinned-distance conjecture**

Lean proves that, for every sufficiently large planar set with no three collinear or no four cocircular, the average and the maximum number of distinct positive distances from a site both exceed one third of the set size by a fixed positive proportion. The same constants work under either hypothesis. [Proof correspondence](../results/erdos-general-position-pinned-distances/FORMALIZATION.md). [First proof](../results/erdos-general-position-pinned-distances/PROOF.md) · [Arbitrary-collinearity proof](../results/erdos-general-position-pinned-distances/ARBITRARY-COLLINEARITIES.md) · [Review and finite checks](../results/erdos-general-position-pinned-distances/UNRESTRICTED-REVIEW.md). The [site-centered partial results](../results/erdos-general-position-pinned-distances/README.md#circles-centered-at-sites) include [active bisector concentration and a rate for the sampled hull](../results/erdos-general-position-pinned-distances/CONE-EXPANSION.md). The linked page gives the written arguments, reviews and finite checks. These site-centered results have no Lean verification.

## Receipt 14

**Caiolo–Ferroni–Hoster conjecture**

For every prime power q ≥ 17, Lean constructs the simple rank-five matroid, counts its flat flags, and proves both dual polynomials fail to split over the reals. The quartic is positive on the real line; the quintic has the single simple real root −1. [Theorem](../lean/Conjectures/CaioloFerroniHoster.lean) · [Review and replay](../results/caiolo-ferroni-hoster/LEAN_REVIEW.md) · Supplement: dual Chow real-rootedness holds exactly in ranks at most four ([theorem](../lean/Conjectures/CaioloFerroniHosterRanks.lean), [scope](../results/caiolo-ferroni-hoster/RANKS.md)). The [inverse-KL first-index supplement](../results/caiolo-ferroni-hoster/FIRST-INDEX.md) has independent written review and exact arithmetic checks. Its inverse-polynomial assertions have no Lean formalization. · [External Lean](verification/prior-art-audit-20261214/lean-credit.md)

## Receipt 15

**Brown–Mol's conjecture**

Lean proves the explicit 1001-vertex counterexample and that all sufficiently large members of the literal tree family have diameter four and a nonzero subtree root in the forbidden disk. It counts actual connected induced vertex sets and establishes the infinite family through local analytic inverses and logarithmic derivatives. The [exact threshold of 41 branches](../results/brown-mol/THRESHOLD.md) is a separate written supplement. Strict standalone compilation, all-owned axiom audit and stock-kernel replay passed; the combined repository gate is pending.

## Receipt 16

**Chen–Kitaev–Zhang's record conjectures**

Lean proves the original Conjectures 1 and 3 for actual separable-permutation classes and all four record statistics, with every stated length and singleton case. The credited source-pinned trureturing proof supplies the previously resolved Conjecture 2 tail and permutation decomposition; direct Pell certificates prove the remaining low-record comparisons. Strict standalone compilation, a 1,132-theorem axiom audit and isolated stock-kernel replay passed; the combined repository gate is pending.

## Receipt 17

**Circulants with circular chromatic index in the upper half**

The two proofs give the regularity, vertex connectivity and exact circular chromatic indices for every member of the 4g-regular family and for the degree-18 graph on 25 vertices. Further search exclusions are separate. [Accepted proof](https://prove2.me/submissions/f51dc838-8043-4a83-99ed-db130e22f37f) · [Second proof](https://prove2.me/submissions/909252e4-5638-4384-b3f3-4cb15c5d6687). [Shared proof and scope](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/circular-index-upper-half-circulants/README.md).

## Receipt 18

**Baricz–Pogány's asymptotic-coefficient positivity conjecture**

Original factorial products, formal division, all-degree strict positivity and the explicit lower bound are proved. The source coefficient recurrence uniquely determines the same sequence; its inequality is now an explicit endpoint. Strict compilation, an all-owned audit of 65 declarations/55 theorem declarations and all seven required endpoints, and stock-kernel replay passed. [Local receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-named-20261121/baricz-receipt.json); combined repository gate pending. Source-access and priority limits are unchanged.

## Receipt 19

**Johnson–Kaya–Matzke conjecture on Babai spectra of paths**

Lean proves the exact spectrum interval for every `n ≥ 2` and `1 ≤ k < n`, using the actual `SimpleGraph.chromaticNumber` of the distance graph on `Fin n`. It proves the independence and coloring bounds, greedy coloring, and modular-coloring/clique realization of every allowed value. Strict compilation, an all-owned audit of 43 declarations/39 theorem declarations and all 12 required endpoints, and stock-kernel replay passed. No published input remains a hypothesis. [Local receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-named-20261121/babai-receipt.json); the combined repository gate and hosted validation remain separate.

## Receipt 20

**Bernardi–Morales's delta-process conjecture**

Lean proves published Conjectures 27–28 for all admissible parameters: the literal delta-map tree count for every fixed color map, and the complete marked interval-event count and source probability determinant for every fixed surjection. Full subsets, singleton complements and the singular averaging case are included. The 13-module closure passed strict compilation with warnings treated as errors, an all-owned audit of 269 declarations (205 theorem declarations and 23 required endpoints), and independent replay by the pinned stock kernel. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted. [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-named-20261121/bernardi-receipt.json). Combined package gate and hosted validation remain separate.

## Receipt 21

**Gilmore's crossing–nesting conjecture**

Lean proves the full crossing–nesting identity for the stabilized product-defined matrix, with alignment and size refinements, over every commutative ring. Canonical matching lists enumerate exactly the literal perfect matchings; their weights count the actual crossing, nesting and alignment inequalities. Fresh strict compilation, the all-owned audit of 449 declarations (346 theorem declarations, including private declarations) and all 20 required endpoints, and stock-kernel replay passed. [Local receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-named-20261121/gilmore-receipt.json). The combined repository gate and hosted validation are separate.

## Receipt 22

**Buys–van den Heuvel–Kang’s average-degree occupancy conjecture**

`BuysOccupancyAsymptotic.conjecture12` proves [Conjecture 12](../results/buys-van-den-heuvel-kang-occupancy/PROOF.md) for all finite triangle-free graphs. It is the case $`t=1`$ of `uniform_asymptotic`, which covers every fugacity $`0\lt t\le1`$ and follows from the [pointwise theorem](../results/buys-van-den-heuvel-kang-occupancy/POINTWISE.md) `BuysOccupancyLambert.conjecture12_redux`. The separate free-energy proof is not formalized. [Scope](../results/buys-van-den-heuvel-kang-occupancy/FORMALIZATION.md)

## Receipt 23

**Zhang's Question 8.4: deletion values of the lonely runner**

Lean proves the exact values in both ranges for every n≥3, 1≤r≤n−1, and the strict inequality for n≥4, using actual real distances and speeds. The small-deletion upper bound is proved internally via rational maximizers and the modular certificate; Liu's theorem is not assumed. The seven-module closure passed local kernel replay, and the theorem endpoints use only allowed axioms. Full repository gate pending. · [Current scoped replay](../results/zhang-deletion-values/FORMALIZATION.md).

## Receipt 24

**Lê–Qiu’s order ratio for cyclic groups**

With no assumed hypothesis, `LeQiuExactRatio.g_eq` proves $`g(\mathbb{Z}/n\mathbb{Z})=(n-1)/D(n)`$ for every $`n\ge10`$, `ratio_eq_iff` characterizes the maximizers as pairs with generating difference and least weak order, `g_lt_of_not_isAddCyclic` proves that noncyclic abelian groups of the same order have smaller maximum, `g_two` and `g_small` cover orders two to nine, and `g_isBigO` proves the asymptotic $`\sqrt{n/3}+O(n^{1/4})`$. The finite checks run in the kernel. [Scope](../results/le-qiu-order-ratio/FORMALIZATION.md)

## Receipt 25

**Letac’s dice conjecture with at most two representations per sum**

`LetacUnfairDice.letac_unfair_dice_two_representations` proves the written partial theorem for arbitrary finite supports in $`\mathbb Z`$ and arbitrary real probabilities: if X + Y is uniform on its support and every integer has at most two representations, then X and Y are uniform and every attainable sum has exactly one representation. The unrestricted conjecture is not covered. [Scope](../results/letac-unfair-dice/FORMALIZATION.md) · [Lean](../lean/Conjectures/LetacUnfairDice.lean)

## Receipt 26

**Grekos’s typical order problem**

`GrekosTypicalOrder.S_three_eq_five` proves $`S(3)=5`$ for subsets of $`\mathbb N`$ with no assumed theorem, including the lower-bound construction ([lower.md](../results/grekos-typical-order/lower.md)), and the upper bound `S_three_le_five`. The reduction from integer sets bounded below to subsets of $`\mathbb N`$ and the extension to infinite abelian groups are not formalized. [Scope](../results/grekos-typical-order/FORMALIZATION.md) · [Lean](../lean/Conjectures/GrekosTypicalOrder/GapDone.lean)

## Receipt 27

**Davies–Kang occupancy conjecture**

`DaviesKangOccupancy.davies_kang_occupancy` proves Conjecture A for every finite simple graph and every activity $`\lambda>0`$: the hard-core occupancy is at least $`\sum_v\lambda/(1+(d(v)+1)\lambda)`$, with equality exactly for disjoint unions of cliques. `davies_kang_weighted` proves the weighted form with arbitrary activities $`x_v\ge0`$ and its equality case. The positive-correlation step uses Mathlib's four functions theorem instead of the written coupling. [Scope](../results/davies-kang-occupancy/FORMALIZATION.md)

## Receipt 28

**Misère Domination Game**

`MisereDominationGame.misere_domination_paths_and_cycles` proves the classification for every order: on Mathlib's `pathGraph n` the second player wins exactly for $`n=1`$, $`n=5`$ and $`n\equiv2\pmod 4`$; on `cycleGraph n` the first player wins exactly for $`n=4`$, $`n=8`$ and $`n\ge13`$ with $`n\equiv1\pmod4`$. The game is defined directly on the graph under the misère convention. `HA` and `HB` prove the outcome rule for all sums of octal 0.337 heaps in a summary-coordinate form. The periodicity disproof and the follow-up quotient and cycle-sum pages remain written. [Scope](../results/misere-domination-game/FORMALIZATION.md)

## Receipt 29

**Draganić and Girão’s linear chord question**

`LinearChordFraction.linear_chord_fraction` proves that for every $`d\ge1`$, $`\varepsilon\gt0`$ and $`g`$ there are arbitrarily large finite simple bipartite graphs, in Mathlib’s `SimpleGraph`, with minimum degree at least $`d`$, every cycle longer than $`g`$, and fewer than $`\varepsilon\ell`$ chords on every cycle of length $`\ell`$. The matching lemma, the deterministic estimate, the attachment construction and the cycle count are all proved; no external theorem enters as a hypothesis. [Scope](../results/linear-chord-fraction/FORMALIZATION.md)

## Receipt 30

**Martins’s sharp counting question for minimal covering systems**

`Erdos1188MartinsUpperBound.limits` proves with no hypothesis that $`k(x)/x`$ and $`\log F(x)/(x\log x)`$ both tend to $`1-\log2`$. `Erdos1188CoveringSystems.lower_bound` gives the lower halves by the new [construction](../results/erdos-1188-covering-systems/proof.md), and `Erdos1188MartinsUpperBound.martinsUpper` proves Martins’s upper bounds. `Erdos1188MartinsUpperBound.proportion_omitting_le` shows that systems omitting many eligible moduli are rare. The statement on prescribing large moduli in the proof’s last section is not formalized. [Scope](../results/erdos-1188-covering-systems/FORMALIZATION.md)

## Receipt 31

**Chae–Lee’s vanishing exponent conjecture**

`ChaeLeeLargeOrder.exponent_tends_to_zero` proves that for every $`\varepsilon\gt0`$ and all large $`k`$, every finite abelian group $`G`$ of large enough order has a set $`S`$ with at most $`\lvert G\rvert^{\varepsilon}`$ missing elements that is not a $`k`$-fold sumset. `main_theorem` gives the quantitative bound with exponent $`1/L+1-(1-1/b)^2`$, and `selection_lemma` the common-summand selection. No external theorem enters as a hypothesis. [Scope](../results/chae-lee-large-order/FORMALIZATION.md)

## Receipt 32

**Pikhurko–Yang–Zhu’s augmented pentagon problem**

`TuranAugmentedPentagonDensity.augmented_density_bounds` proves for every finite graph $`F`$ of chromatic number three and every $`r\ge2`$ that the Turán density of $`F^{(r)}`$ exists and lies between $`1/(728r)`$ and $`1/r`$. `augmented_pentagon_density_bounds` is the five-cycle. The lower bound uses the [construction](../results/turan-augmented-pentagon/PROOF.md) `TuranAugmentedPentagon.main_theorem`. No theorem is assumed. [Scope](../results/turan-augmented-pentagon/FORMALIZATION.md)

## Receipt 33

**Erdős’s jump conjecture for 4-graphs**

`Erdos1075UniformityFour.not_isJump_three_thirtyseconds` proves that $`3/32`$ is not a jump for 4-uniform hypergraphs, with `IsJump` the Erdős–Frankl–Rödl definition. `main_theorem` gives the construction: for every $`\gamma\gt4^{-4}`$ there is $`\varepsilon\gt0`$ such that all large $`N`$ admit a 4-graph with at least $`(1+\varepsilon)(N/4)^4`$ edges in which every nonempty $`m`$-set spans fewer than $`\gamma m^4`$ edges. The Lagrangian bounds, the cycle gain and the blow-up are all proved. The classical fact that smaller thresholds are jumps is not formalized. [Scope](../results/erdos-1075-uniformity-four/FORMALIZATION.md)

## Receipt 34

**Černý’s conjecture for swaps and directed three-cycles (partial)**

`CernyTwoPositions.cerny_swaps_three_cycles` proves that if a set of letters on $`n`$ states contains swaps and directed three-cycles with connected supports and also a singular letter, then some reset word has length at most $`(n-1)^2`$. `two_positions` proves the routing theorem: with at least two occupied positions and $`r`$ holes, any two positions can be filled in at most $`2r`$ moves, and `path_two_positions_sharp_iff` shows this is sharp on the path. [Scope](../results/cerny-two-positions/FORMALIZATION.md)

## Receipt 35

**Blanco–Criado–Santos on cosimple zonotope containment**

`CosimpleZonotopeContainment.question_1_17_negative` proves that the explicit 36-dimensional cosimple lattice zonotope with 38 generators (half-sides 3 and 5) contains no translate of any strong lonely runner zonotope with 37 generators. `CosimpleZonotopeFamily.cosimple_zonotope_family` gives such examples with $`d+k`$ generators in arbitrarily large dimensions $`d`$ for every $`k\ge2`$. In both, every spanning cosimple list of nonzero lattice vectors whose zonotope has a translate inside agrees with the generators up to order and signs. [Scope](../results/cosimple-zonotope-containment/FORMALIZATION.md)

## Receipt 36

**Jeffries’s hypertournament conjecture**

`JeffriesHypertournaments.jeffries_conjecture_6_27` proves Conjecture 6.27: there is $`g`$ such that for all $`n`$ and $`r\ge2`$ and every prescription of weak orders on the groups of 2 to $`r`$ players, $`n`$ dice with $`g(r)\cdot n!`$ faces and distinct positive labels realize every prescribed order through their win counts. `JeffriesHypertournamentsPolynomial.jeffries_conjecture_6_27_polynomial` proves the same with $`O_r(n^r)`$ faces for $`n\ge1`$. The exact score formulas are proved too, so ties are exact. [Scope](../results/jeffries-hypertournaments/FORMALIZATION.md)

## Receipt 37

**Erdős’s square-modulus density question**

`Erdos676SquareDensity.erdos676_density_criterion` proves Theorem 1: for widths $`0\le w_m\le m^2`$ and $`a_0\ge1`$, the integers with no representation $`n=am^2+b`$, $`a\ge a_0`$, $`0\le b\lt w_m`$ have a natural density, which is positive exactly when every $`w_m\lt m^2`$ and $`\sum w_m/m^2\lt\infty`$. `Erdos676Concentration` proves the uniform estimate (Theorem 2), the strong law for random profinite integers (Corollary 3) and the metric statement for almost every real number (Corollary 4). No theorem is assumed. [Scope](../results/erdos-676-square-density/FORMALIZATION.md)

## Receipt 38

**Zhu’s vertex coloring game questions**

`ZhuColoringGame.zhu_reversal` proves the theorem for all integers $`6\le k\lt L`$: a finite connected graph has chromatic number $`k`$ and game chromatic number $`k`$, yet Bob wins the coloring game with every palette size from $`k+1`$ through $`L`$. `gr_reversal` states the same for the explicit graph of the construction. The game is modelled with inductive winning strategies, and determinacy is proved (`bobWins_iff_not_aliceWins`). The vertex count and the optional endgame searches are not part of the statement. [Scope](../results/zhu-coloring-game/FORMALIZATION.md)

## Receipt 39

**Erdős’s subset-sum cardinality problem**

`Erdos789SimultaneousCongruences.HasCertificate.isAdmissible` proves that simultaneous-congruence certificates certify admissibility, and `maxFailLen_order` proves that the greatest failing length for lists of nonzero integers of absolute value at most $`k^{2k}`$ has order $`k^2\log k/\log\log k`$, both directions, as in the [partial result](../results/erdos-789-simultaneous-congruences/README.md). The prime-sum estimates come from Mathlib’s Chebyshev bounds; no analytic fact is assumed. Elias disproved the general square-root lower bound. The formalization covers the certificate method. [Scope](../results/erdos-789-simultaneous-congruences/FORMALIZATION.md)

## Receipt 40

**Bukh’s algebraically independent distance conjecture**

`BukhRate.exact_rate` proves the rate $`m^{-k+o(k)}`$ in every dimension from two up, and `exists_independent_distances` gives finite point sets that need $`m^{-k}`$ colours. `exists_colorable_iff` describes the sets of distances with a finite colouring. `BukhIndependentDistances.bukh_question_false_dim` is a separate finite proof from dimension three up. The transfer of colourings and the explicit bound in the plane are not covered. [Scope](../results/bukh-independent-distances/FORMALIZATION.md)

## Receipt 41

**Erdős’s reciprocal growth question for consecutive sums**

`ErdosReciprocalGrowthDivisorBound.erdos_consecutive_reciprocal_growth` proves with no hypothesis that a [sequence](../results/erdos-consecutive-reciprocal-growth/README.md) of positive integers, none a sum of two or more consecutive terms, has reciprocal sum below $`x`$ of exact order $`(\log\log x)^2`$. `ErdosConsecutiveReciprocalGrowth` gives the construction. In place of Ford’s divisor estimate, `ErdosReciprocalGrowthDivisorBound.fordHypothesis` proves a weaker bound that suffices. [Scope](../results/erdos-consecutive-reciprocal-growth/FORMALIZATION.md)

## Receipt 42

**Chandran–Di Stefano–Haritha–Thomas–Tuite general-position conjecture**

`GeneralPositionNordhausGaddum.igp_add_igp_compl_le` and `igp_mul_igp_compl_le` prove both [general-position assertions](../results/general-position-nordhaus-gaddum/README.md) for every finite simple graph on $`n`$ vertices: $`\chi_{gp,i}(G)+\chi_{gp,i}(\overline G)\le n+1`$ and $`\chi_{gp,i}(G)\,\chi_{gp,i}(\overline G)\le((n+1)/2)^2`$. The mixed inequality (1) and Gallai’s lower bound for critical graphs are proved too. No published result enters as a hypothesis. [Scope](../results/general-position-nordhaus-gaddum/FORMALIZATION.md)
