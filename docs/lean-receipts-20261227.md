# Lean proof notes and verification records

The [status table](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/lean-status.md) records the results with Lean proofs. These notes preserve the proof links and scope from the [27 December report](https://github.com/1337isnot1337/solved-conjectures/blob/a7c3123f4feaaf7847b3f0b0bc627e9d80feaba8/docs/lean-status.md).

## Routing

**Černý’s conjecture for swaps and directed three-cycles**

The [written proof](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/cerny-two-positions) uses a sharp bound for reaching two target states. The [review and finite checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/cerny-two-positions/ROUTING-AUDIT.md) cover the routing argument. The [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/cerny-two-positions/FORMALIZATION.md) is complete.

## Votes

**Sample compression and fractional Helly order**

The [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/sample-compression-votes/PROOF.md) gives sharp bounds for intersections and for first-representative votes. [Lean covers all but the upper vote bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/sample-compression-votes/FORMALIZATION.md), which assumes the ε-net theorem. The [scope audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/sample-compression-votes/AUDIT.md) explains why the message-size question remains open.

## Products

**Koiran’s real τ-conjecture for two products**

The [superlinear construction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/koiran-real-tau/LOWER.md) has a [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/koiran-real-tau/FORMALIZATION.md). The upper bounds, including the [sharp bound for divisibility chains](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/koiran-real-tau/PROOF.md), are written only. The [exact checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/koiran-real-tau/check.py) cover examples.

## Tutte

**Bencs–Csikvári’s Tutte limit for regular graphs**

Lean proves that the [Tutte growth rate](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/random-cluster-regular) exists, with bridgeless graphs required on the axis $`x=0`$. The explicit formulas have a written proof and [finite checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/random-cluster-regular/AUDIT.md) only. [Scope](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/random-cluster-regular/FORMALIZATION.md)

## Cycles

**Féray’s cycle limits for positive non-power words**

Lean proves the [general cycle limits](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/feray-nonpower-words/FORMALIZATION.md), including convergence in the sum norm. The [specific word στσ²τ²](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/feray-conjugate-power-word) has additional mixing and rate theorems. The [joint free-group extension](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/feray-nonpower-words/JOINT-CYCLES.md) has a [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/feray-nonpower-words/JOINT-LEAN.md) for fixed finite families of nonidentity words, including inverses, powers and shared generators.

## Markov

**Markov uniqueness and large prime powers**

The [power bounds](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/markov-uniqueness/power-bounds.md) have a written proof and [internal review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/markov-uniqueness/power-audit.md). The arithmetic checks cover identities and constants. The [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/markov-uniqueness/FORMALIZATION.md) proves both power bounds. Unrestricted uniqueness remains open.

## Reconstruction

**Harary’s edge reconstruction conjecture**

The [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/edge-reconstruction/FORMALIZATION.md) proves the minimum-degree layers and the four-vertex path conditions, including the stripping of isolated vertices. The [spectral conditions](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/edge-reconstruction/RESOLVENT.md) have written proofs only.

## Similarity

**Erdős similarity for two summands**

The [written theorem](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-120-similarity) permits arbitrary decay of one summand. The [exact checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-120-similarity/check_sumsets.py) illustrate the argument. It has a [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-120-similarity/FORMALIZATION.md) and no independent review. Erdős 120 remains open.

## Bases

**Erdős–Turán additive basis conjecture**

The [numeral-language and prescribed-subset results](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-turan-additive-basis) have written proofs. The example checks cover grammar substitutions and read-once paths. The [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-turan-additive-basis/FORMALIZATION.md) covers reflected patterns.

## Traces

**Holroyd–Talbot trace limits and signed lifts**

The [near-extremal obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/holroyd-talbot/NEAR-EXTREMAL-TRACE-OBSTRUCTION.md) and the [signed-lift equality theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/holroyd-talbot/SIGNED-LIFT-RIGIDITY.md) for EKR bases are [proved in Lean](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/holroyd-talbot/FORMALIZATION.md). The [recognition theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/holroyd-talbot/TRACE-RECOGNITION.md) is written only. No independent mathematical review.

## Hadamard

The [19 November automorphism report](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/formalization.md#hadamard-automorphism-lane-19-november-2026) uses 37 distinct proof modules. Some modules occur in more than one check. The table gives the original counts for each check.

| Component | Snapshot | Modules replayed | Project theorems audited | Receipt |
| --- | --- | ---: | ---: | --- |
| Arithmetic and integral-basis coefficients | `56cb125e` | 5 | 38 | [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/hadamard-automorphism-arithmetic-56cb125e.json) |
| Literal Fourier matrix and determinant quotient | `ee1be6e0` | 6 | 32 | [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/hadamard-automorphism-fourier-ee1be6e0.json) |
| Signed normalization and cycle coordinates | `e9a9bb45` | 7 | 100 | [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/hadamard-automorphism-permutation-e9a9bb45.json) |
| Quadratic field and constructed-prime class order | `ae7871fc` | 9 | 111 | [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/hadamard-automorphism-class-order-ae7871fc.json) |
| Cyclotomic unit descent and norm exclusion | `7098a0e8` | 12 | 128 | [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/hadamard-automorphism-cyclotomic-7098a0e8.json) |
| Complete matrix and signed-group assembly | `fb6b6e06` | 28 | 297 | [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/hadamard-automorphism-assembly-fb6b6e06.json) |
| Independent relative-ideal-norm proof | `fb6b6e06` | 15 | 164 | [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/hadamard-automorphism-class-alternative-fb6b6e06.json) |
| Quadratic-field uniqueness and integer-coordinate iff | `0a1deef7` | 16 | 157 | [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/hadamard-automorphism-quadratic-model-0a1deef7.json) |

## Real thresholds

[Lean proves the proper real-threshold case of Conjecture 6](https://github.com/1337isnot1337/solved-conjectures/blob/main/lean/Conjectures/SteinkeZakynthinou.lean). For every positive sample size the same measurable learner works for every iid labeled distribution and every fixed sample. Its outputs are finite closed thresholds. Lean bounds original paired-pool CMI by 3.83 nats or 6 bits and expected empirical excess by $`512/\sqrt n`$, including arbitrary ties and label noise. The source statement in bits with the infimum over all thresholds is `SteinkeZakynthinou.properThresholdTheorem_bits`. The written proof supplies separate efficiency and determinism extensions. The original formalization passed pinned kernel replay and a standalone audit of 806 declarations against the standard axiom whitelist. The sharpened source theorem is `SteinkeZakynthinou.properThresholdTheorem_source_sharp`.

## Earlier resolution

Gröchenig’s upper-density result is excluded after a [checked earlier resolution](https://github.com/1337isnot1337/solved-conjectures/tree/research/research/bounty-continuation-2026-11-21/grochenig-prior-resolution/). Its independent proof and verification receipts remain in [immutable Git history](https://github.com/1337isnot1337/solved-conjectures/blob/628270dc5e07d7924de265d2ac1beee4b5634b80/docs/verification/lean-grochenig-20261121/receipt.json). The reused KVZ results remain active.

## Three written proofs

The [Gilboa–Hefetz comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gilboa-hefetz-degree/README.md) has a [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gilboa-hefetz-degree/PROOF.md) and [independent reviews](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gilboa-hefetz-degree/REVIEW.md). A [Python check](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gilboa-hefetz-degree/check.py) covers the first strict example. It was later [formalized in Lean](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gilboa-hefetz-degree/FORMALIZATION.md).

The [rainbow rectangle classification](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/cho-rainbow-rectangles/README.md) has a [written review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/cho-rainbow-rectangles/AUDIT.md). The Python checks cover a finite range. The theorem was later [formalized in Lean](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/cho-rainbow-rectangles/FORMALIZATION.md).

The [congruence for small covers of Latin squares](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/best-marbach-stones-wanless/README.md) has a [written review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/best-marbach-stones-wanless/COVER-REVIEW.md) and direct counts in small orders. Both the square case and the extension to higher dimensions were later [formalized in Lean](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/best-marbach-stones-wanless/FORMALIZATION.md).

## Marble problem

The [marble problem](https://github.com/1337isnot1337/solved-conjectures/tree/main/docs/xkcd-2529) has a targeted Lean build, declaration audit and kernel replay covering 178 modules and 157 required names. The exact count and the two limiting regimes use the uniform law on completed self-avoiding walks. The [extra quantitative estimate](https://github.com/1337isnot1337/solved-conjectures/blob/main/lean/Conjectures/Asides/Xkcd2529Conditional.lean) has two explicit hypotheses.

## Repeated pairs

**Erdős–Galvin–Hajnal’s repeated-pair partition problem**

`EGHRepeatedPairPartition.pairRainbow_implies_arrowT6` proves the [positive direction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-galvin-hajnal-repeated-pair-partition/README.md) $`\aleph_1\to(\aleph_1,T_6)^3`$ from the two-bounded pair-rainbow relation, the explicit hypothesis `PairRainbow`. The combinatorics of the new forcing are proved as plain poset theorems with no hypotheses: free amalgamation keeps the canonical property and omits $`T_5`$ and $`T_6`$, the Δ-system lemma, the Knaster and ccc properties on $`\omega_1`$, and the density step. Forcing metatheory, the consistency of the rainbow relation and the independence conclusion are not formalized. [Scope](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-galvin-hajnal-repeated-pair-partition/FORMALIZATION.md)

## Block tilings

**Rota’s basis conjecture (flag-block transfer)**

`RotaFlagBlockTilings.prescribed_factor_threshold_iff` proves the [prescribed-block criterion](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/rota-flag-block-tilings/PROOF.md). Fix a partition of $`n`$ rows into blocks of size $`s`$ with $`n\gt0`$. Every $`n\times n`$ bipartite graph in which each vertex misses at most $`K`$ opposite vertices admits a factor of complete $`K_{s,s}`$ blocks respecting that partition if and only if $`n\ge2sK`$. `prescribed_factor_budgets_iff` proves the sharp separate-budget criterion $`\min(K_L,m)+\min(K_R,m)\le m`$ with $`m=n/s`$. `flag_transfer` lifts the square Rota statement for each nonunit quotient layer, taken as an explicit hypothesis as in the source, to a Rota transversal decomposition. The irregular-block, multiplicity and repair notes are not formalized. [Scope](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/rota-flag-block-tilings/FORMALIZATION.md)

## Two turns

**Meyniel’s conjecture (partial)**

`MeynielGuardedTerritory.capture_two_turns` proves the [two-turn staging bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/meyniel-cop-number/PROOF.md) for a robber confined to the territory. If every vertex of each part $`R_i`$ of the robber’s territory is within distance two of a stage vertex $`z_i`$, then $`\sum_i\lfloor\sqrt{2\lvert R_i\rvert}\rfloor`$ additional cops suffice after setup for capture within two cop turns. `capture_two_turns_fractional` proves the fractional version, and `capture_two_turns_radius_two` the radius-two corollary. The guards are modelled by confining the robber to the territory. The horizon extension, the mobile endgames and the obstruction notes are not formalized. [Scope](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/meyniel-cop-number/FORMALIZATION.md)

## Order 2396

**Hadamard order-2396 partial results**

The full signed-automorphism group excludes order 479, with both norm proofs checked. The fixed-border common multiplier group is cyclic of order dividing four and every preserving subgroup leaves at least 151 sign orbits. On any finite abelian group with a subgroup of index four, the original four sign rows and raw correlation equations yield an actual bordered Hadamard matrix; normalization, the literal finite border, and all fourteen size-149 baseline patterns are proved. The length-598 order-eleven obstruction is complete. The actual two-row Hadamard construction and quotient transport are checked. For length 1197, the actual common multiplier order is proved to divide 27; exclusion of order 27 and the finite quotient/no-lift certificates remain candidates.

## Cluster profiles

**Erdős–Szekeres convex polygon conjecture (partial)**

`ErdosSzekeresClusterProfiles.OrderedCluster.maxConv_eq`, `maxCap_eq` and `maxCup_eq` prove the exact [gluing formulas](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-szekeres-ordered-cluster-profiles/PROOF.md) with no hypotheses: in an ordered cluster in general position, the maximum convex-position, cap and cup sizes are determined by the representative quotient, the block profiles and the neighbour tests. `conv_exact` and `chain_exact` give upper bounds and show attainment for each feasible index set. `threshold_of_profile_bound` derives the threshold bound, taking the per-block Baek–Balko bound (Theorem 8) as an explicit hypothesis. The recursive profile, quota and arbitrary-slope notes are not formalized. [Scope](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-szekeres-ordered-cluster-profiles/FORMALIZATION.md)

## Set systems

**Gyárfás–Sumner for edge-stable graphs and shift subgraphs**

`GyarfasSumnerSetDefined.gyarfas_sumner_set_defined` proves the [theorem for arbitrary set-defined classes](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gyarfas-sumner-set-defined/PROOF.md) with no hypotheses. For every $`d`$ and finite forest $`F`$ there is $`C`$ such that every finite graph whose vertices are distinct $`d`$-tuples, with adjacency decided by a common test of the cross-equality pattern, and with no induced $`F`$, satisfies $`\chi(G)\le C\,\omega(G)^{2^d-1}`$. The directed-test variant is also proved. The edge-stable theorem, the algebraic applications and the comb-or-ladder theorem have no local formalization. [Hodor, Illingworth, Micek and Steiner](https://github.com/RaphaelSteiner21/gyarfas-sumner/blob/403d60e417e1c7c0c7c25b18bb2e7962ab4c2104/Solution.lean#L9-L14) give the general qualitative theorem. [Scope](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gyarfas-sumner-set-defined/FORMALIZATION.md)

## Essential components

**Ge–Lê’s polynomial essential-component problem**

`GeLeEssentialComponents.exists_set_density_unchanged_by_fg_semigroup_sums` proves the polynomial theorem in Ge and Lê’s truncated form over every finite field: one set of density $`\alpha`$ keeps density $`\alpha`$ after adding any nonempty subset of bounded sums from any finitely generated monoid. `geLe_F2_not_isEssentialComponent` gives the negative answer to their final Problem in $`\mathbb F_2[t]`$. Prove2Me also verified the [integer one-shift estimate](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ge-le-essential-components/FORMALIZATION.md#one-shift-density-gain) by [@Klebiano](https://prove2.me/submissions/2aa5fa68-4bd8-40c8-92d7-c340c4791b5f). The untruncated variant, error rate, deterministic listing algorithm and vector-space construction remain written. [Scope](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ge-le-essential-components/FORMALIZATION.md)

## Inverse switching

**Edel–Pott’s APN switching invariant problem**

`InverseAPNSwitching.inverse_switch_isAPN_iff` proves Theorem 1 over `GaloisField 2 n` for every odd $`n\ge3`$ and $`u\ne0`$: $`I+uf`$ is APN exactly when $`f`$ is a constant plus $`\mathrm{Tr}(Ax+B/x)`$ with $`\mathrm{Tr}(Bu)=0`$. `inverse_switch_finrank` shows that the switches form a subspace of dimension $`2n`$, and `inverse_switch_EA` gives EA equivalence to inversion. Prove2Me verified the [affine orbit criterion](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/inverse-apn-switching/FORMALIZATION.md#affine-orbit-recognition) by [@Klebiano](https://prove2.me/submissions/6c4685a9-358c-448f-a0b3-7000279a84cc). The full graph-symmetry invariant in Theorem 2 remains unproved in Lean. [Scope](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/inverse-apn-switching/FORMALIZATION.md)

## Power graphs

**Mihaila–Thornburgh’s APN power exclude-multiplicity problem**

`DobbertinExcludeMultiplicities.apn_power_exclude_multiplicity` proves the [all-powers theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/dobbertin-exclude-multiplicities/ALL-POWERS.md) on $`\mathrm{GF}(2^n)`$, $`n\ge3`$: every APN power graph is a maximal binary Sidon set, every off-graph point has positive exclude multiplicity, and the multiplicity is at least $`2^n/88-1/3`$ when the first coordinate is nonzero. `apn_power_vertical` gives the vertical bound outside nonzero cubes in even dimension, and `apn_power_distance` the distance bound $`\max\{2,\lceil 2^n/88+2/3\rceil\}`$. No character-sum bound enters as a hypothesis. The Dobbertin asymptotic, the effective Dobbertin bounds and the exact vertical count are not formalized. [Scope](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/dobbertin-exclude-multiplicities/FORMALIZATION.md)
