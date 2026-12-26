# Prove2Me proofs of supporting statements

The 55 statements below come from 49 missions. Each has an accepted proof. Some give examples or prove lemmas used in a larger argument. See the [completed goals](GOALS.md) for the final statements and the [dependency guide](SUPPORT.md) for proof imports.

Prove2Me verified these submissions with Lean 4.33.1 and [Mathlib 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). Dates are acceptance dates in UTC. Each SHA-256 identifies the exact Lean file. The [archive guide](README.md) explains the licences and the scope of these checks.

## A continuum of maximizing root diameters

[Lean statement](../prove2me/missions/curgus-mascioni-frechet/quadratic-nonuniqueness.lean) · [Result](../../results/curgus-mascioni-frechet/) · [Theorem graph](https://prove2.me/theorems/63ec8d73-10e2-595e-9353-d08d21f0d274?view=graph) · [Statement sources](../prove2me/missions/curgus-mascioni-frechet/mission.json)

- [@vincentmele](https://prove2.me/submissions/54d049d9-aa6a-4bf4-bb99-1c095d7609c1) · 2026-12-21 · [Lean proof](live/side/curgus-mascioni-frechet/quadratic-nonuniqueness.lean). SHA-256 `ecad52bb223d78604873828032328ae7c9501841d514ab3b4f9acb312ac5ca8e`.

  For the operator I + D²/2 the maximal root-matching distance in degrees one and two is 1, attained by every X² − w with real w between 0 and 1 inclusive and root diameter 2√w. Cinna Davis gave the written resolution and the quadratic Lean proof, using the estimate in Ćurgus and Mascioni’s Example 12.2. @vincentmele related the operator, root matchings and diameters to the mission definitions. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/6e0c681cee42f7d444cd25e7ed32d37c3be8299d/lean/Conjectures/CurgusMascioniQuadratic.lean)

## A lattice-preserving homogeneous homeomorphism

[Lean statement](../prove2me/missions/athanasiadis-chapoton-polar-duality/geometric-transfer.lean) · [Result](../../results/athanasiadis-chapoton-polar-duality/) · [Theorem graph](https://prove2.me/theorems/5ab20c72-fb49-5ca8-abbb-bbdbffec8fa6?view=graph) · [Statement sources](../prove2me/missions/athanasiadis-chapoton-polar-duality/mission.json)

- [@vincentmele](https://prove2.me/submissions/e5561ff8-c30c-47c2-b44d-91f6b3369eaf) · 2026-12-20 · [Lean proof](live/side/athanasiadis-chapoton-polar-duality/geometric-transfer.lean). SHA-256 `5b2178a395a37dd2aaa6faed02d5baea3d9c4a927c1dd59e6034c7b91bfb2243`.

  For every finite preorder, a positively homogeneous homeomorphism of the ambient real coordinate space carries its polar polytope onto the polar of the reverse preorder and maps the integer lattice onto itself. OpenAI Codex and Cinna Davis used Luo’s gauge and Stanley’s transfer. @AlexisFimeyer formalized the argument in Lean. @vincentmele ported the four modules and proved the two definitions of the polar agree. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/AthanasiadisChapotonPolar.lean)

## A resonant-period solution with a negative point is constant

[Lean statement](../prove2me/missions/steinerberger-one-sided-delay-rigidity/resonant-obstruction.lean) · [Result](../../results/steinerberger-one-sided-delay-rigidity/) · [Theorem graph](https://prove2.me/theorems/ec044918-8ef4-56c7-a264-98dd771dd512?view=graph) · [Statement sources](../prove2me/missions/steinerberger-one-sided-delay-rigidity/mission.json)

- [@vincentmele](https://prove2.me/submissions/b3621b00-e83a-4cf8-b839-d671b68b37a9) · 2026-12-20 · [Lean proof](live/side/steinerberger-one-sided-delay-rigidity/resonant-obstruction.lean). SHA-256 `2efc16ee4cb496d2bf682db03fe1d7c37af2c8114fc0677cc4862db68e978c22`.

  For every positive period T with integer reciprocal, any real C¹ T-periodic function satisfying Steinerberger’s shifted differential identity wherever it is negative is constant if it takes a negative value. @vincentmele supplied a new Mathlib formalization of the resonant obstruction from the written argument curated by OpenAI Codex and Cinna Davis. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/results/steinerberger-one-sided-delay-rigidity/PROOF.md)

## A square-root-logarithmic lower bound on nonreal roots

[Lean statement](../prove2me/missions/alexandersson-transportation/growth.lean) · [Result](../../results/alexandersson-transportation/) · [Theorem graph](https://prove2.me/theorems/6dd3044b-798f-58d4-a0b5-ad2e09f437ea?view=graph) · [Statement sources](../prove2me/missions/alexandersson-transportation/mission.json)

- [@vincentmele](https://prove2.me/submissions/d158f2df-a46a-4e17-b99a-98959cc1e6ec) · 2026-12-20 · [Lean proof](live/side/alexandersson-transportation/growth.lean). SHA-256 `bcf2b20a01787123146f9a61b1707260157e2928c1e8f44866616b32e8dba94a`.

  For some c > 0 and all sufficiently large m, the transportation polytope with row margins (1, 1, m) and column margins (2, 1, …, 1) has at least c√(m log m) nonreal zeros in its Ehrhart numerator, counted with multiplicity. Xiaxia Guan and Xian’an Jin obtained the numerator formula. @vincentmele ported OpenAI Codex and Cinna Davis’s Lean proof and identified the mission’s table counts and complex polynomial with the original ones. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/TransportationNonrealGrowth.lean) · [Series identity](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/TransportationSeries.lean)

## A sublinear transversal bound for induced-biclique-free graphs

[Lean statement](../prove2me/missions/erdos-611-clique-transversals/induced-biclique-upper-bound.lean) · [Result](../../results/erdos-611-clique-transversals/) · [Theorem graph](https://prove2.me/theorems/9e27cd1e-1101-523d-b511-dc50b2e1fd45?view=graph) · [Statement sources](../prove2me/missions/erdos-611-clique-transversals/mission.json)

- [@soup](https://prove2.me/submissions/5bd7037c-1c63-41de-a318-9946c3b98810) · 2026-12-18 · [Lean proof](live/side/erdos-611-clique-transversals/induced-biclique-upper-bound.lean). SHA-256 `8daaeeb2cdf0d903012160a9e0f5e2b420c26316e7b9b269b72faa032c136524`.

  For fixed integers s,t ≥ 2 and 0 < c < 1, every sufficiently large n-vertex graph with no induced complete bipartite graph K(s,t) has a set of O(n / log log n) vertices meeting every maximal independent set of size at least cn. @soup formalized Cinna Davis’s induced-biclique bound for the Bollobás–Erdős–Tuza problem. Jaaaayden contributed a separate Lean proof with Claude Opus 5.6. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/09e0daa78c5e9162ace331c85de4bb282c954b39/results/erdos-611-clique-transversals/INDUCED-BICLIQUES.md) · [Separate proof](https://github.com/1337isnot1337/solved-conjectures/blob/096db225844bf2959c018cc36616ed6cec8fed30/integrations/mission-proofs/induced_biclique_upper_bound.lean)

## All even degrees from eight and degrees congruent to one from 21

[Lean statement](../prove2me/missions/circular-index-upper-half-delta-2-mod-4/covered-degrees.lean) · [Result](../../results/circular-index-upper-half-delta-2-mod-4/) · [Theorem graph](https://prove2.me/theorems/b17e6b95-cb49-5208-a6f2-8fd8f37ad6f8?view=graph) · [Statement sources](../prove2me/missions/circular-index-upper-half-delta-2-mod-4/mission.json)

- [@vincentmele](https://prove2.me/submissions/4b0c70ee-ee33-4d4f-abf9-b333831a1157) · 2026-12-20 · [Lean proof](live/side/circular-index-upper-half-delta-2-mod-4/covered-degrees.lean). SHA-256 `2eb45407bc4710af793fac21c20b55a69347f19c45e92a10587bde6eee5a19f9`.

  For every even d ≥ 8 and every d ≥ 21 congruent to 1 modulo 4, some finite simple graph of maximum degree d has circular chromatic index strictly between d + 1/2 and d + 1. @aadrianvv contributed the constructions and certificates with Claude Opus 5.5. @vincentmele ported the Lean proofs by OpenAI Codex and Cinna Davis and matched both the degree and circular index definitions. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/516fc1f9917db994c95417a3631392ac39cb13d2/lean/Conjectures/CircularInsertionFamilies.lean)

## All points have frequency at least 657/1000

[Lean statement](../prove2me/missions/frankl-generator-high-girth/linearity.lean) · [Result](../../results/frankl-generator-families/) · [Theorem graph](https://prove2.me/theorems/46539eeb-2dd8-571e-bb14-a8f7c548a6dc?view=graph) · [Statement sources](../prove2me/missions/frankl-generator-high-girth/mission.json)

- [@vincentmele](https://prove2.me/submissions/ef498e14-1077-46b4-801f-b25cd610ba0e) · 2026-12-21 · [Lean proof](live/side/frankl-generator-high-girth/linearity.lean). SHA-256 `9b1c05ecd5710985c7ed070d054ff35e38bbb18a54aeb31c380e213eb89f0a13`.

  For a finite family of k-element sets with k ≥ 15, each point in exactly three sets and any two distinct sets sharing at most one point, every point belongs to at least 657/1000 of the distinct unions, including the empty union in the count. @vincentmele ported Cinna Davis’s 16 Lean modules for large generators and indexed the generators by the members of the family. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/FranklLargeTheorem.lean)

## Attainment of the maximum unshifted root modulus

[Lean statement](../prove2me/missions/vishnyakova-root-radius/sharp-radius.lean) · [Result](../../results/vishnyakova-root-radius/) · [Theorem graph](https://prove2.me/theorems/0317c297-b8f6-5552-8dbd-a9676e03cd68?view=graph) · [Statement sources](../prove2me/missions/vishnyakova-root-radius/mission.json)

- [@kaiyue](https://prove2.me/submissions/e77fcdf5-804a-4aa9-828c-841536609180) · 2026-12-14 · [Lean proof](live/side/vishnyakova-root-radius/sharp-radius.lean). SHA-256 `fe272992d05a1bcc2cadbdbfbaa04a8f863c88d75af16e7a9726bd6cef3fbcda`.

  For every degree n ≥ 1 and real weight b > 0, taking all n interpolation parameters equal to 1 yields the root −(n−1+b), establishing attainment of the claimed radius without proving the universal disk bound. @kaiyue formalized the sharpness witness in Cinna Davis’s weighted radius proof using the finite Chu–Vandermonde identity. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/21ea77089d0b0d0001acf03c890e641965f56289/results/vishnyakova-root-radius/PROOF.md) · [Full radius theorem](https://github.com/1337isnot1337/solved-conjectures/blob/7aaa11001ae4d0bfcfb64f63794f5a116914d011/lean/Conjectures/VishnyakovaExtremal.lean)

## Both full outcome sets fail semilinearity

[Lean statement](../prove2me/missions/planar-subtraction-games/both-nonsemilinear.lean) · [Result](../../results/planar-subtraction-games/) · [Theorem graph](https://prove2.me/theorems/41b86d6f-9968-5d2e-96ea-b503de666a6e?view=graph) · [Statement sources](../prove2me/missions/planar-subtraction-games/mission.json)

- [@ichxorya](https://prove2.me/submissions/45f30062-debf-4603-b183-81b87cb0763c) · 2026-12-17 · [Lean proof](live/side/planar-subtraction-games/both-nonsemilinear.lean). SHA-256 `f12dd486bef02782cbe556fcbb00b21cd6a2ab91843b0288b834727daeb7d54d`.

  For NHLOCAL’s fixed 15-move normal-play planar subtraction game on all nonnegative integer pairs, neither the winning set nor the losing set is a finite union of linear sets, disproving Gurvich–Vyalyi Conjecture 2. NHLOCAL contributed the construction, proof and original Lean 4.19 formalization with OpenAI ChatGPT (GPT-6.2). @ichxorya supplied the Prove2Me Lean proof of nonsemilinearity for both outcome classes. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/e0a95d728c13a61baca79ed8c078b89a4937d428/results/planar-subtraction-games/PROOF.md) · [Earlier Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/e0a95d728c13a61baca79ed8c078b89a4937d428/lean/Conjectures/NHLocalPlanar.lean) · [Contribution](https://github.com/1337isnot1337/solved-conjectures/issues/997#issuecomment-7212302602)

## Conjecture 1 — The normalized marked cycle converges to uniform

[Lean statement](../prove2me/missions/feray-conjugate-power-mixing/marked-cycle-uniform.lean) · [Result](../../results/feray-conjugate-power-word/) · [Theorem graph](https://prove2.me/theorems/dd599d05-1b94-5464-965e-2b97136f3bd2?view=graph) · [Statement sources](../prove2me/missions/feray-conjugate-power-mixing/mission.json)

- [@vincentmele](https://prove2.me/submissions/81633f98-c258-44c7-8cf1-1aa18444162a) · 2026-12-21 · [Lean proof](live/side/feray-conjugate-power-mixing/marked-cycle-uniform.lean). SHA-256 `c5838b3b44d61872ef8b3dee96f7bd49ed1a8fc5acf9e98d83ea8a8dc1efb8d7`.

  For independent uniform σ and τ in Sₙ, the length of the cycle of στσ²τ² containing the marked letter, divided by n, converges in distribution to the uniform law on [0, 1]. Cinna Davis wrote the argument and the first Lean lemmas. Wade Davis (@WadeDavis) completed the formalization with OpenAI Codex. @vincentmele ported the 74 modules to Lean 4.33.1 and identified the two distribution functions by reflexivity. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/FerayWordConclusions.lean#L55-L57)

## Conjecture 2 — Ranked normalized cycles converge to PD(1)

[Lean statement](../prove2me/missions/feray-conjugate-power-mixing/ranked-cycles-poisson-dirichlet.lean) · [Result](../../results/feray-conjugate-power-word/) · [Theorem graph](https://prove2.me/theorems/16038b6e-067c-5eda-93d6-2e3d2bc7ac64?view=graph) · [Statement sources](../prove2me/missions/feray-conjugate-power-mixing/mission.json)

- [@vincentmele](https://prove2.me/submissions/26cd63c9-432f-470a-b21e-da08d296c00b) · 2026-12-21 · [Lean proof](live/side/feray-conjugate-power-mixing/ranked-cycles-poisson-dirichlet.lean). SHA-256 `d253964362cad9ad4cfa679623daabb569daca8c71a6af9f91813aa27c45961f`.

  For independent uniform σ and τ in Sₙ, the ranked cycle lengths of στσ²τ² divided by n converge in distribution to Poisson–Dirichlet with parameter one, tested against every bounded continuous function on real sequences. Cinna Davis wrote the argument and the first Lean lemmas. Wade Davis (@WadeDavis) completed the formalization with OpenAI Codex. @vincentmele ported the 74 modules to Lean 4.33.1 and applied the ranked-cycle theorem directly. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/FerayWordConclusions.lean#L59-L62)

## Degree deficit for actual planar configurations

[Lean statement](../prove2me/missions/erdos-gyarfas-point-degree-spectrum/planar-linear-deficit.lean) · [Result](../../results/erdos-gyarfas-point-degree-spectrum/) · [Theorem graph](https://prove2.me/theorems/497bbdb7-a23c-57f8-b839-44134267ca3e?view=graph) · [Statement sources](../prove2me/missions/erdos-gyarfas-point-degree-spectrum/mission.json)

- [@ichxorya](https://prove2.me/submissions/e8e8ca8c-2b76-4fb7-8d96-4ad0f7cc58f3) · 2026-12-16 · [Lean proof](live/side/erdos-gyarfas-point-degree-spectrum/planar-linear-deficit.lean). SHA-256 `d614cd92d0958f022c6d28b5b2eaa8e80c5d7b325773ef3d7f0c1fd861269a62`.

  For any n ≥ 3 distinct points in the real plane, the number of distinct point degrees, counting the spanned lines through each point, is at most (16n − 13)/17. @ichxorya extended their Lean proof of Cinna Davis’s finite linear-space bound to real planar sets, handling collinear sets separately. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-gyarfas-point-degree-spectrum/PROOF.md)

## Every winning Maker host needs the stated exponential degree

[Lean statement](../prove2me/missions/cioba-savvas-shutout-number/exponential-degree-bound.lean) · [Result](../../results/cioba-savvas-shutout-number/) · [Theorem graph](https://prove2.me/theorems/5c1c8690-af1f-5594-8ead-b150c175a571?view=graph) · [Statement sources](../prove2me/missions/cioba-savvas-shutout-number/mission.json)

- [@ichxorya](https://prove2.me/submissions/a5f97353-17e2-4027-83cc-babe56701e79) · 2026-12-17 · [Lean proof](live/side/cioba-savvas-shutout-number/exponential-degree-bound.lean). SHA-256 `bdf1e757f22872d877a6f1c905c29d360c7faec1a90b4e75ad4b7be273bb72b6`.

  For every positive integer s, Breaker can prevent an immediate free s-star on every finite simple graph of maximum degree strictly less than 2ˢ/8. OpenAI Codex and Cinna Davis adapted Chen–Chen–Yang’s degree-game argument. Carlos Roberto Martim Junior used Antigravity with Gemini 4 Carbon for the Lean proof and Gemini 4 Neon for review. @ichxorya ported the proof and matched the game recursions and maximum degrees. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/CiobaSavvasShutout.lean)

## Exact lower-degree bound at large root diameter

[Lean statement](../prove2me/missions/curgus-mascioni-frechet/loss-at-infinity.lean) · [Result](../../results/curgus-mascioni-frechet/) · [Theorem graph](https://prove2.me/theorems/fff16536-0a0c-5697-bf69-24306a477a58?view=graph) · [Statement sources](../prove2me/missions/curgus-mascioni-frechet/mission.json)

- [@vincentmele](https://prove2.me/submissions/86dd1781-7de0-4386-8db0-86659cbb508b) · 2026-12-24 · [Lean proof](live/side/curgus-mascioni-frechet/loss-at-infinity.lean). SHA-256 `c516a92abc1de5af653d6590785b52f3b0a2ab05e94dfc8250d21a32340ea92c`.

  For n ≥ 2 and a complex constant-coefficient differential operator of order at most n with nonzero constant term, the supremum of the root-matching distance over degree-n polynomials of root diameter at least R tends to the optimum in degrees 1 through n − 1 as R tends to infinity. @vincentmele ported Cinna Davis’s quadratic Lean results and @FarzanAhmedHossain’s formalization with Claude Opus 5.6 of Cinna Davis’s argument at infinity. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/f0e1fdd06233e1522bc1eabe91db7e3231e44d9e/lean/Conjectures/CurgusMascioniExtremizer.lean) · [Quadratic case](https://github.com/1337isnot1337/solved-conjectures/blob/6e0c681cee42f7d444cd25e7ed32d37c3be8299d/lean/Conjectures/CurgusMascioniQuadratic.lean)

## Exact normalization including the boundary and reachable prefixes

[Lean statement](../prove2me/missions/liang-03123-slice/exact-normalization.lean) · [Result](../../results/liang-03123-slice/) · [Theorem graph](https://prove2.me/theorems/56ce2146-3ff5-50fe-a09d-d5c401995aba?view=graph) · [Statement sources](../prove2me/missions/liang-03123-slice/mission.json)

- [@ichxorya](https://prove2.me/submissions/68e5edea-ac9f-4c37-ba5d-75d8177539cf) · 2026-12-17 · [Lean proof](live/side/liang-03123-slice/exact-normalization.lean). SHA-256 `cf2de11abe772c935392c9b37e879b5b9d1a676099e52d28e99dead2a0f726c2`.

  In misère 0.3123, for all natural a ≤ b ≤ 2 and m,d ≥ 0, the outcome of (a,b,m,m+d) is unchanged when m and d are independently reduced modulo seven starting at thresholds 19 and 6 respectively, leaving smaller values unchanged. @ichxorya formalized the exact normalization for Cinna Davis’s solution to Liang’s Open Problem 6.2. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/e0a95d728c13a61baca79ed8c078b89a4937d428/results/liang-03123-slice/PROOF.md)

## Explicit failure at exponent three

[Lean statement](../prove2me/missions/cardon-zero-sector/cubic-witness.lean) · [Result](../../results/cardon-zero-sector/) · [Theorem graph](https://prove2.me/theorems/3dfad763-2c78-5ebc-b92d-b53569e3596a?view=graph) · [Statement sources](../prove2me/missions/cardon-zero-sector/mission.json)

- [@vincentmele](https://prove2.me/submissions/cda47c76-6bd8-4bc9-98de-19ff4a1b18b3) · 2026-12-20 · [Lean proof](live/side/cardon-zero-sector/cubic-witness.lean). SHA-256 `c19939019fc3b1e2f617fc911036a09d69e98e925cbed1fae30d57b28863cabf`.

  For p = 3 and α = log(16/15)/6 the diagonal operator with multipliers exp(−αk³) fails to reduce zero sectors, disproving the proposed characterization in Question 6.1. OpenAI Codex and Cinna Davis gave the cubic counterexample and its Lean proof. @vincentmele ported the file and applied the original theorem directly to the mission definitions. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/CardonZeroSector.lean)

## Explicit higher-dimensional analytic family with exact growing optimal length

[Lean statement](../prove2me/missions/steinerberger-flat-torus-length/unstable-length.lean) · [Result](../../results/steinerberger-closed-geodesic-compactness/) · [Theorem graph](https://prove2.me/theorems/a6d7e220-0fa9-5039-bf48-1295b81e1086?view=graph) · [Statement sources](../prove2me/missions/steinerberger-flat-torus-length/mission.json)

- [@Nickrobbins95](https://prove2.me/submissions/97d76092-245b-4b6b-b44b-0b53e1347fbc) · 2026-12-23 · [Lean proof](live/side/steinerberger-flat-torus-length/unstable-length.lean). SHA-256 `15b52cb9858a570e2700641ce9f02a2620dbfe2c354444299c3257d9fadd4b76`.

  For positive integers m and N, the specified cosine family on the flat torus of dimension m+2 has maximum absolute geodesic average m+exp(−N²) and shortest primitive maximizing length √(1+N²), without a formal smooth-convergence bound. @Nickrobbins95 formalized the explicit family from Cinna Davis’s written length argument. Jaaaayden contributed a separate Lean proof using Claude Opus 5.6. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/d26f1486c7760a06fccc923707e30549accc8b57/results/steinerberger-closed-geodesic-compactness/LENGTH.md) · [Separate proof](https://github.com/1337isnot1337/solved-conjectures/blob/f45f1798363a3cce6d38e6bf541cadf6a6bc16fb/integrations/mission-proofs/unstable_length.lean)

## Four restrictions decreasing from one record

[Lean statement](../prove2me/missions/chen-kitaev-zhang-records/four-component-distributions.lean) · [Result](../../results/chen-kitaev-zhang-records/) · [Theorem graph](https://prove2.me/theorems/f52badec-31a9-5d94-bd83-399a43dda382?view=graph) · [Statement sources](../prove2me/missions/chen-kitaev-zhang-records/mission.json)

- [@vincentmele](https://prove2.me/submissions/3bba58c3-258a-4793-9e23-1440de5620d6) · 2026-12-20 · [Lean proof](live/side/chen-kitaev-zhang-records/four-component-distributions.lean). SHA-256 `e1f5c2b0bc0cdfad1360819f76199c4594e0e48672a439e576e70c56f2ab250b`.

  At every positive length, counts decrease weakly from one record onward for right maxima and left minima of reducible separable permutations and for left maxima and right minima of irreducible ones, proving Chen–Kitaev–Zhang Conjecture 3. OpenAI Codex and Cinna Davis combined the trureturing project’s earlier tail proof and decomposition with new coefficient comparisons. @vincentmele ported the Lean modules and proved that the pattern, class and record counts agree. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/CKZBridge.lean)

## Least bulk diagonal and eventual edge periods

[Lean statement](../prove2me/missions/liang-slice-period/exact-periods.lean) · [Result](../../results/liang-slice-period/) · [Theorem graph](https://prove2.me/theorems/e2c414b6-51e4-5f08-9974-9937c632f9c4?view=graph) · [Statement sources](../prove2me/missions/liang-slice-period/mission.json)

- [@ichxorya](https://prove2.me/submissions/e1a5a161-d5fc-4553-8eaf-0211f43972bc) · 2026-12-17 · [Lean proof](live/side/liang-slice-period/exact-periods.lean). SHA-256 `134d7a2e409fe7a35f3caf13013588b5dfb1a39143eacfee1301b0ba16450355`.

  In misère 0.3102, the slice (2,m,m+g) has least positive eventual diagonal period four uniformly over all gaps g ≥ 0, and the edge (2,2,2+g) has least positive eventual gap period five. @ichxorya formalized the least-period assertions of Cinna Davis’s counterexample to Liang’s Conjecture 4.3. The separate shared Lean proof was contributed by @Jaaaayden and found by Claude Opus 5.5. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/e0a95d728c13a61baca79ed8c078b89a4937d428/results/liang-slice-period/PROOF.md) · [Period proof](https://github.com/1337isnot1337/solved-conjectures/blob/e0a95d728c13a61baca79ed8c078b89a4937d428/lean/Conjectures/LiangSlicePeriod.lean)

## Least eventual period and earliest start

[Lean statement](../prove2me/missions/cut-arithmetic-periodicity/optimal-period.lean) · [Result](../../results/cut-arithmetic-periodicity/) · [Theorem graph](https://prove2.me/theorems/a486d1ea-35e7-5bf0-bc5f-d3f4a5e6ef1d?view=graph) · [Statement sources](../prove2me/missions/cut-arithmetic-periodicity/mission.json)

- [@ichxorya](https://prove2.me/submissions/6670983d-5876-4e79-baf6-bcb8c037de3f) · 2026-12-16 · [Lean proof](live/side/cut-arithmetic-periodicity/optimal-period.lean). SHA-256 `44635a7607c5c00dae12864627974f03ea49534480f9a936a7978497aef6cefa`.

  The explicit CUT sequence has least positive additive period 12, increment 8 and earliest starting pile 7 for that period, leaving the game recurrence to a separate proof. OpenAI Codex and Cinna Davis gave the written calculation for the two games of Dailly, Duchêne, Larsson and Paris. @ichxorya proved optimality in Lean by checking the twelve residue classes. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/c92bea2652da44079f45dbf1cf29878f7a269daa/results/cut-arithmetic-periodicity/PROOF.md)

## Minimum limiting density has decay exponent at least one half

[Lean statement](../prove2me/missions/erdos-hammer-838/extremal-density.lean) · [Result](../../results/erdos-hammer-838/) · [Theorem graph](https://prove2.me/theorems/66792f7c-e0ae-5e1c-b0bc-d6f4ffa8977e?view=graph) · [Statement sources](../prove2me/missions/erdos-hammer-838/mission.json)

- [@soup](https://prove2.me/submissions/97d3651a-140e-4caa-82d2-e6e4f1233b5e) · 2026-12-20 · [Lean proof](live/side/erdos-hammer-838/extremal-density.lean). SHA-256 `b2443f43713a85fde7b90eac3df16442fe4986d01748e470e2443f9463395658`.

  For each k ≥ 3 the minimum fraction of convex k-subsets among n planar points in general position has a limit as n grows, and for every ε > 0 that limit is at most 2^(−(1/2 − ε)k²) for all sufficiently large k. @soup formalized the balanced Erdős–Szekeres substitution argument of OpenAI Codex and Cinna Davis. Nikol Savova supplied earlier substitution counts for the finite problem. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/44df818f6acde0c803cbca15127bdb5a27190054/results/erdos-hammer-838/DENSITY.md) · [Separate proof](https://github.com/1337isnot1337/solved-conjectures/blob/f45f1798363a3cce6d38e6bf541cadf6a6bc16fb/integrations/mission-proofs/extremal_density.lean)

## Mixed bound with ordinary complement chromatic number

[Lean statement](../prove2me/missions/general-position-nordhaus-gaddum/mixed-color-bound.lean) · [Result](../../results/general-position-nordhaus-gaddum/) · [Theorem graph](https://prove2.me/theorems/d300a27d-498f-52b2-bcdc-647e0f8f51c6?view=graph) · [Statement sources](../prove2me/missions/general-position-nordhaus-gaddum/mission.json)

- [@vincentmele](https://prove2.me/submissions/597b67d2-d796-46a5-b6f8-cdc84ce256ef) · 2026-12-21 · [Lean proof](live/side/general-position-nordhaus-gaddum/mixed-color-bound.lean). SHA-256 `9cf5b032929348bcab76c3e6d0b4ffe1917e9ca37d101a8b4977bf602d0e96b0`.

  For every simple graph on n vertices, including disconnected graphs, the independent general-position chromatic number plus the ordinary chromatic number of its complement is at most n+1, proving the mixed inequality used in Conjecture 9.3. Written proof by Cinna Davis. Original Lean by Claude Opus 5.5, integrated by Cinna Davis. @vincentmele ported eight modules, adjusted the Tutte–Berge proof for Lean 4.33.1 and added the colouring bridges. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/GeneralPositionNordhausGaddum.lean)

## Polynomial independence-number bound for every sail-free colored linear triple system

[Lean statement](../prove2me/missions/multicolor-steiner-sail/linear-threshold.lean) · [Result](../../results/multicolor-steiner-sail/) · [Theorem graph](https://prove2.me/theorems/f100d5fc-b26f-50da-832a-d5ddb4ef0bb6?view=graph) · [Statement sources](../prove2me/missions/multicolor-steiner-sail/mission.json)

- [@vincentmele](https://prove2.me/submissions/33c4f466-cc3f-47f9-a3e6-f0a94bf78a80) · 2026-12-20 · [Lean proof](live/side/multicolor-steiner-sail/linear-threshold.lean). SHA-256 `00564a573856751f1c4bcad8bd9b5bfde9d16f5d4e22456b4367a57325711f1a`.

  For every integer t ≥ 1 there is a constant C > 0 such that every n-vertex linear triple system with independence number at most a and a t-coloring of its blocks without a monochromatic sail satisfies n ≤ C a^(2−2^(−t)). Granath, Gyárfás, Hardee, Watson and Wu posed the problem. OpenAI Codex and Cinna Davis supplied the written argument. Jaaaayden supplied the Lean proof written by Claude Opus 5.5 in an automated proving harness. @vincentmele ported the existing repository adaptation to Prove2Me. [Lean source](https://github.com/Jaaaayden/erdos-lean-proofs/blob/0bececa0313285a61ee2ecaee9c04bc044e8d076/ErdosLeanProofs/Prove2MeMulticolorSteinerSails/linear_threshold.lean) · [Archived proof](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/integrations/mission-proofs/linear_threshold.lean) · [Shared proof](https://github.com/1337isnot1337/solved-conjectures/blob/e0a95d728c13a61baca79ed8c078b89a4937d428/lean/Conjectures/MulticolorSteinerSails.lean)

## Sharp leading term with an order n⁻² error

[Lean statement](../prove2me/missions/feray-conjugate-power-mixing/mixing-rate.lean) · [Result](../../results/feray-conjugate-power-word/) · [Theorem graph](https://prove2.me/theorems/3e62dfa5-2a8d-5661-acf4-b7496d3fa302?view=graph) · [Statement sources](../prove2me/missions/feray-conjugate-power-mixing/mission.json)

- [@vincentmele](https://prove2.me/submissions/bc2c3756-df4d-4d7e-bf59-d1de4e6190a7) · 2026-12-21 · [Lean proof](live/side/feray-conjugate-power-mixing/mixing-rate.lean). SHA-256 `a8bf44344e8fe6fb9b4340c56931e6f14558484d018067aa5c690eac1016a926`.

  For independent uniform σ and τ in Sₙ, the total variation distance from the law of στσ²τ² to uniform is e⁻¹/(n − 1) + O(n⁻²). Cinna Davis wrote the argument and the first Lean lemmas. Wade Davis (@WadeDavis) completed the formalization with OpenAI Codex. @vincentmele ported the 74 modules to Lean 4.33.1 and identified the two definitions of total variation by reflexivity. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/FerayWordConclusions.lean#L47-L50)

## Sharp triangle-free witness without an infinite biclique

[Lean statement](../prove2me/missions/rainbow-star-girth-obstruction/triangle-free-without-infinite-biclique.lean) · [Result](../../results/erdos-galvin-hajnal-rainbow-star-girth/) · [Theorem graph](https://prove2.me/theorems/a4d1809b-cfeb-5c97-9c49-e957ca87ea37?view=graph) · [Statement sources](../prove2me/missions/rainbow-star-girth-obstruction/mission.json)

- [@ichxorya](https://prove2.me/submissions/68d46f55-14c9-440a-a234-91ae317daeac) · 2026-12-16 · [Lean proof](live/side/rainbow-star-girth-obstruction/triangle-free-without-infinite-biclique.lean). SHA-256 `2c85ef6de2653588ceffe57f7075bb2a0df873142be5459e080a771ad77195fe`.

  There exists a triangle-free graph on the natural numbers with no complete bipartite subgraph having both sides infinite and a fixed natural-number edge labelling such that every finite vertex coloring leaves a vertex joined to same-colored neighbors by every label. Cinna Davis and the repository research team supplied the strengthened rainbow-star construction for Erdős–Galvin–Hajnal Problem 7. Codex in the WadeDavis session coordinated publication and independently checked the argument. @ichxorya formalized the construction in Lean. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/erdos-galvin-hajnal-rainbow-star-girth/PROOF.md)

## Strict increase from a genus depending on r

[Lean statement](../prove2me/missions/cyrusian-kaplan-ordinarization/eventually-strict.lean) · [Result](../../results/cyrusian-kaplan-ordinarization/) · [Theorem graph](https://prove2.me/theorems/1680417d-5300-550d-ad43-922b9c59f13c?view=graph) · [Statement sources](../prove2me/missions/cyrusian-kaplan-ordinarization/mission.json)

- [@vincentmele](https://prove2.me/submissions/4c9f20b9-00dd-4328-9818-0e06c444d8f1) · 2026-12-20 · [Lean proof](live/side/cyrusian-kaplan-ordinarization/eventually-strict.lean). SHA-256 `848acb35f40e021e501743c9b51a82b3e07eca752038d06056a3d94e9304c316`.

  For each fixed positive ordinarization number r, the number of numerical semigroups of genus g and ordinarization number r increases strictly from g to g + 1 for all sufficiently large g. Akul Kumar proved eventual monotonicity earlier. OpenAI Codex and Cinna Davis gave a second argument using the encoding of Cyrusian, Kaplan and Bras-Amorós. @vincentmele ported the Lean proof and identified the two counting functions. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/9d56548914c285fda74303bdd9de1cf6d5bd4bd6/lean/Conjectures/CyrusianKaplanFullCheckpoint.lean) · [Earlier monotonicity proof](https://doi.org/10.5281/zenodo.24430898)

## Strict positivity and equality in every proposed test

[Lean statement](../prove2me/missions/dospolova-germanskov-zaporozhets/all-necessary-inequalities.lean) · [Result](../../results/dospolova-germanskov-zaporozhets/) · [Theorem graph](https://prove2.me/theorems/151a24c3-c08a-507e-b3e5-e8cc6ee8f26e?view=graph) · [Statement sources](../prove2me/missions/dospolova-germanskov-zaporozhets/mission.json)

- [@jianyq](https://prove2.me/submissions/9928f669-0161-4d7d-b89c-ba220ee1e910) · 2026-12-14 · [Lean proof](live/side/dospolova-germanskov-zaporozhets/all-necessary-inequalities.lean). SHA-256 `44f3f92d002d302f00b7229c277872731bde7e102aeab3d30af83aa81662ebd9`.

  For every c > 0 the sequence cᵏ/k! starts at 1, is positive and attains equality in every proposed ultra-log-concavity inequality, leaving geometric nonrealizability outside this proof. @jianyq used the factorial recurrence to verify the inequalities of Dospolova, Germanskov and Zaporozhets for the counterexamples of OpenAI Codex and Cinna Davis. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/ca195a285f5c5a8a915d58ec42096e9fb99232c5/results/dospolova-germanskov-zaporozhets/PROOF.md) · [Setup](https://github.com/1337isnot1337/solved-conjectures/blob/9176483da6b36fa8743d425513ad35bbf678b4fc/lean/Conjectures/DospolovaGermanskovZaporozhets.lean)

## The 18-connected circulant of index 75/4

[Lean statement](../prove2me/missions/circular-index-upper-half-circulants/denominator-four.lean) · [Result](../../results/circular-index-upper-half-circulants/) · [Theorem graph](https://prove2.me/theorems/11730fd8-beae-5707-b02f-b3bc80bc2364?view=graph) · [Statement sources](../prove2me/missions/circular-index-upper-half-circulants/mission.json)

- [@vincentmele](https://prove2.me/submissions/909252e4-5638-4384-b3f3-4cb15c5d6687) · 2026-12-20 · [Lean proof](live/side/circular-index-upper-half-circulants/denominator-four.lean). SHA-256 `27c677d493b5ec98e8b65554ef98d9498bd1800f2289a133471e3d6af0d310de`.

  The circulant on 25 vertices with steps 1 through 3 and 7 through 12 is 18-regular, stays connected after deletion of fewer than 18 vertices and has circular chromatic index 75/4. @aadrianvv constructed this example with Claude Opus 5.5. @vincentmele ported the Lean proof by OpenAI Codex and Cinna Davis and identified the two graph and coloring definitions. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/0474fef815bda6dd641b82490a42b3f07cc150f9/lean/Conjectures/CircularIndexTheorems.lean)

## The acyclic 13-cell example has linear coefficient −1/17160

[Lean statement](../prove2me/missions/fmp-cylindric/relaxed-seam-counterexample.lean) · [Result](../../results/fmp-cylindric/) · [Theorem graph](https://prove2.me/theorems/e1a6ff1a-be12-5ee3-845b-cd7cbd0ed71e?view=graph) · [Statement sources](../prove2me/missions/fmp-cylindric/mission.json)

- [@vincentmele](https://prove2.me/submissions/b7f784bc-f13c-4f84-b5a9-9b835f63b86e) · 2026-12-21 · [Lean proof](live/side/fmp-cylindric/relaxed-seam-counterexample.lean). SHA-256 `c879424689d5759fa1cf36833ecffbb9633bb5b5281c0b8a5d68a66f9fc8ef65`.

  For the acyclic 13-cell example with the relaxed seam, the polynomial counting fillings for all positive integer bounds has linear coefficient −1/17160. @vincentmele ported Cinna Davis’s Lean encoding and sample counts and added the decomposition by image size, the coefficient calculation and the comparison with the mission definitions. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/FMPCylindric.lean)

## The additional one-edge arm preserves decomposability under the two tests

[Lean statement](../prove2me/missions/hornak-wozniak/admissible-four-arms.lean) · [Result](../../results/hornak-wozniak/) · [Theorem graph](https://prove2.me/theorems/bf49c70c-ff5a-5e21-85d6-0d7961e787d3?view=graph) · [Statement sources](../prove2me/missions/hornak-wozniak/mission.json)

- [@vincentmele](https://prove2.me/submissions/b3f81e53-c0cc-4aaf-8e8b-f9880e139cad) · 2026-12-24 · [Lean proof](live/side/hornak-wozniak/admissible-four-arms.lean). SHA-256 `6f401680c7706ff8907160ded0e13136d080b745c20010efe8e9dac5dc5a5f71`.

  For integers 2 ≤ a ≤ b ≤ c, if the arm orders (a,b,c) and (2,a,b,c) both pass all five admissibility tests for every modulus from 1 through a+b−2, the four-arm tree admits a connected vertex partition for every list of positive sizes summing to its order, proving §4 Conjecture 2. Written proof and earlier Lean modules by Cinna Davis. Claude Opus 5.6 completed the Lean proof of both conjectures and the existence theorem. @vincentmele ported the repository development and exposed the four-arm theorem. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/6cb76194d22a6701160008d038cd763f6b38a5ac/lean/Conjectures/HornakWozniakAVD.lean)

## The certified alternate recurrence

[Lean statement](../prove2me/missions/kauers-koutschan-recurrence/alternate-order-thirteen.lean) · [Result](../../results/kauers-koutschan-recurrence/) · [Theorem graph](https://prove2.me/theorems/b1a193c6-6278-5c26-9a6d-3dc2ae1a2494?view=graph) · [Statement sources](../prove2me/missions/kauers-koutschan-recurrence/mission.json)

- [@vincentmele](https://prove2.me/submissions/0b9f3524-90c0-4c36-b190-75a28fb106ba) · 2026-12-20 · [Lean proof](live/side/kauers-koutschan-recurrence/alternate-order-thirteen.lean). SHA-256 `6c5df001d888a32798cc01367c887f52c66e5c4e1de8ef372944db817c130bba`.

  For every n ≥ 0, the number of permutations of n elements with no rise of exactly two across positions two apart satisfies the factorized Spahn–Zeilberger order-thirteen recurrence for A189281, the alternate operator in Challenge 1. Spahn and Zeilberger published the operator, factorized by Mark van Hoeij. Cinna Davis committed the proof and Lean formalization in the collection curated with OpenAI Codex. @vincentmele ported 38 modules and added the permutation-count and recurrence bridges. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/KauersKoutschanSupplement.lean)

## The exact bilinear growth constant

[Lean statement](../prove2me/missions/nathanson-sidon-systems/bilinear-limit.lean) · [Result](../../results/nathanson-sidon-systems/) · [Theorem graph](https://prove2.me/theorems/1b332424-768e-5946-9abe-ce8f7972fbf2?view=graph) · [Statement sources](../prove2me/missions/nathanson-sidon-systems/mission.json)

- [@soup](https://prove2.me/submissions/53fe21c9-78e4-4c2b-a2da-f8c2d8076526) · 2026-12-18 · [Lean proof](live/side/nathanson-sidon-systems/bilinear-limit.lean). SHA-256 `ea68a0d2bf735e43ae73063201e96b550136f2173193255cc02fe130dbe4857f`.

  For every pair of nonzero integer coefficients u and v, the square of the largest common size of two possibly different subsets of [1,N] on whose Cartesian product ux+vy is injective, divided by N, tends to (|u|+|v|)/gcd(|u|,|v|) as N tends to infinity. Melvyn Nathanson posed the questions. OpenAI Codex and Cinna Davis supplied the published mathematical result. @soup formalized the exact two-variable limit in Lean. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/e0a95d728c13a61baca79ed8c078b89a4937d428/results/nathanson-sidon-systems/PROOF.md)

## The exact determinant over any commutative ring

[Lean statement](../prove2me/missions/zhu-jacobi-stirling/determinant-formula.lean) · [Result](../../results/zhu-jacobi-stirling/) · [Theorem graph](https://prove2.me/theorems/8302e980-9b54-51d0-a5eb-704b661db3ce?view=graph) · [Statement sources](../prove2me/missions/zhu-jacobi-stirling/mission.json)

- [Yasufumi Nakata](https://prove2.me/submissions/01927ca7-03ba-491c-8482-6b95b872cc0b) · 2026-12-08 · [Lean proof](live/side/zhu-jacobi-stirling/determinant-formula.lean). SHA-256 `4fc458d979a22ff8b4b84cb206dc0ad8e539adf227248cdd7117ef24474960f4`.

  For all a, b and x in any commutative ring, the leading 3×3 Hankel determinant of Zhu’s unweighted generalized Jacobi–Stirling row polynomials equals 2x³((a+b)(2a+b)(3a+b)−2a²x), with coefficient extraction and the quantified disproof left separate. @Yasufumi Nakata formalized the determinant identity from Cinna Davis’s disproof. Joshua W. Davis independently obtained the same counterexample. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/ef48eb78921621ca09ab246ae8f32e85e043387a/lean/Conjectures/ZhuJacobiStirling.lean)

## The exact smaller counterexample

[Lean statement](../prove2me/missions/gawron-miska-ulas-thue-morse-valuation/exponent-seventeen.lean) · [Result](../../results/gawron-miska-ulas-thue-morse-valuation/) · [Theorem graph](https://prove2.me/theorems/ac8c35ae-6eb9-5baf-ae2e-691824d2f59f?view=graph) · [Statement sources](../prove2me/missions/gawron-miska-ulas-thue-morse-valuation/mission.json)

- [@ichxorya](https://prove2.me/submissions/8697aa0c-03db-41cb-a14d-416c910b8f71) · 2026-12-11 · [Lean proof](live/side/gawron-miska-ulas-thue-morse-valuation/exponent-seventeen.lean). SHA-256 `55e59d9782e82be83dd9c99dac31cd8c53a334a5524075f6097541afd78b66d8`.

  In the seventeenth power of the Thue–Morse series, the coefficients of degrees 503 and 504 have 2-adic valuations 18 and 19, disproving block constancy in Conjecture 5.2. @ichxorya verified the exponent-17 witness of OpenAI Codex and Cinna Davis in Lean by truncated convolution modulo 2²⁰. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/66d9c8fa81d004e8448e45000a02471973cc702a/results/gawron-miska-ulas-thue-morse-valuation/PROOF.md)

## The exact threshold at the first index

[Lean statement](../prove2me/missions/heim-neuhauser-plane-partition-polynomization/sharp-first-comparison.lean) · [Result](../../results/heim-neuhauser-plane-partition-polynomization/) · [Theorem graph](https://prove2.me/theorems/add6c76d-9c5e-5a64-8147-cac142f9a539?view=graph) · [Statement sources](../prove2me/missions/heim-neuhauser-plane-partition-polynomization/mission.json)

- [@garyholm](https://prove2.me/submissions/2ef7e924-043d-45e2-9d51-1f388b10524a) · 2026-12-08 · [Lean proof](live/side/heim-neuhauser-plane-partition-polynomization/sharp-first-comparison.lean). SHA-256 `6a528524a7829400c4843afce0c26f70682a688b5dcbdb7d688187eec4007a77`.

  For every real x > 0, the square root of the second plane-partition polynomial x(x+5)/2 is strictly less than the first polynomial x exactly when x > 5, establishing the sharp first comparison in Heim–Neuhauser Conjecture 1. @garyholm formalized the first comparison directly from the divisor-square coefficient recursion. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/e0a95d728c13a61baca79ed8c078b89a4937d428/results/heim-neuhauser-plane-partition-polynomization/PROOF.md)

## The exact threshold for coverage modulo one

[Lean statement](../prove2me/missions/gravgaard-lee-diameter-condition/residue-threshold.lean) · [Result](../../results/gravgaard-lee-diameter-condition/) · [Theorem graph](https://prove2.me/theorems/8377e475-6664-5bc2-a5da-37445d68ad6d?view=graph) · [Statement sources](../prove2me/missions/gravgaard-lee-diameter-condition/mission.json)

- [@vincentmele](https://prove2.me/submissions/0603a748-89a9-4aa1-8964-d8a7d981511d) · 2026-12-20 · [Lean proof](live/side/gravgaard-lee-diameter-condition/residue-threshold.lean). SHA-256 `4659b76371c0272a939f5315d2ce1a17d9782c3420f84b472a2ed79da5b2bb9a`.

  For every finite family of integer lower digit bounds kᵢ ≥ 2, the sum of the corresponding infinite-expansion Lüroth sets covers every residue modulo one exactly when the sum of (kᵢ−1)/(kᵢ(kᵢ−1)−1) is at least one. Resolution by Cinna Davis. AlexisFimeyer formalized the diameter theorem over the repository’s earlier Lüroth modules, curated by OpenAI Codex and Cinna Davis. @vincentmele ported eight modules and added the digit-set, sumset and residue bridges. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/GravgaardLeeDiameter.lean)

## The explicit 71-vertex graph is also a counterexample

[Lean statement](../prove2me/missions/alexandersson-graphical-dist/explicit-witness.lean) · [Result](../../results/alexandersson-graphical-dist/) · [Theorem graph](https://prove2.me/theorems/1c974063-aeb4-5f76-9d76-9b59e45a965f?view=graph) · [Statement sources](../prove2me/missions/alexandersson-graphical-dist/mission.json)

- [@vincentmele](https://prove2.me/submissions/7701b957-673d-47c4-8a8e-6611bffab744) · 2026-12-24 · [Lean proof](live/side/alexandersson-graphical-dist/explicit-witness.lean). SHA-256 `f555b45268bfe0d75c2859b10b3ab57387312724672920f3d0aa21c7261ebbfc`.

  The graphical dist polynomial of the specified ordered graph on 71 vertices has a nonreal zero. OpenAI Codex and Cinna Davis constructed the example. @vincentmele ported the Lean proof by @FarzanAhmedHossain with Claude Opus 5.6, which builds on Cinna Davis’s coefficient and root lemmas. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/58d3b629f751a8a866df684400151a1d86b045e9/lean/Conjectures/GraphicalDistFamily.lean) · [Family proof](https://prove2.me/submissions/1396e140-6c00-4ed6-92b7-16c208f6000c)

## The explicit large-group threshold and density gap

[Lean statement](../prove2me/missions/byrne-tait-odd-sidon/uniform-gap.lean) · [Result](../../results/byrne-tait-odd-sidon/) · [Theorem graph](https://prove2.me/theorems/66067a49-42ca-5f1a-81b6-0bc35326b6e7?view=graph) · [Statement sources](../prove2me/missions/byrne-tait-odd-sidon/mission.json)

- [@kaiyue](https://prove2.me/submissions/42fb359c-404d-42a0-84a5-cc0730e88ffd) · 2026-12-14 · [Lean proof](live/side/byrne-tait-odd-sidon/uniform-gap.lean). SHA-256 `f1f977c17552819abcfe458d6af8d4828c9107e260d87e6657d255ac4acad7df`.

  For k ≥ 2 and a finite group of order N ≥ 2(2h)ᵏ with an abelian subgroup of index h ≥ 2, every set of size m with injective ordered k-fold multiplication satisfies the bound mᵏ(1 + 1/(2(h − 1))ᵏ) ≤ N. Mengdi Yao settled the odd case for normal abelian subgroups. Cinna Davis’s argument allows nonnormal subgroups. @kaiyue proved the uniform bound in Lean. @aflah02 contributed the separate repository formalization with GPT-6.2 Astra. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/byrne-tait-odd-sidon/PROOF.md) · [Earlier result](https://doi.org/10.5281/zenodo.22918720) · [Formalization](https://github.com/1337isnot1337/solved-conjectures/pull/1001)

## The failure ratio is arbitrarily large

[Lean statement](../prove2me/missions/ferroni-higashitani-early-interior-ehrhart/unbounded-ratio.lean) · [Result](../../results/ferroni-higashitani-early-interior-ehrhart/) · [Theorem graph](https://prove2.me/theorems/c7bb72c3-c051-5816-9f14-f454225261d9?view=graph) · [Statement sources](../prove2me/missions/ferroni-higashitani-early-interior-ehrhart/mission.json)

- [@vincentmele](https://prove2.me/submissions/833c9b69-32e7-4e0c-8ccf-b365b82cff4d) · 2026-12-20 · [Lean proof](live/side/ferroni-higashitani-early-interior-ehrhart/unbounded-ratio.lean). SHA-256 `c1db351751e8419f574ac679a71996595524e1c8954387f0ad74903ecc0f428c`.

  Across full-dimensional lattice polytopes with the integer decomposition property and positive second interior count, the product of the first and third interior counts divided by the square of the second is unbounded as the dimension varies. @vincentmele ported the Lean construction of OpenAI Codex and Cinna Davis based on Ferroni’s Cayley boxes, extended the coordinate change to every parameter and proved the growth estimate in Lean. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/FerroniHigashitani.lean)

## The first-player cycle outcome

[Lean statement](../prove2me/missions/misere-domination-game/cycle-outcome.lean) · [Result](../../results/misere-domination-game/) · [Theorem graph](https://prove2.me/theorems/a5bdbdce-a180-5da1-bcc2-a19d240e69b2?view=graph) · [Statement sources](../prove2me/missions/misere-domination-game/mission.json)

- [@vincentmele](https://prove2.me/submissions/69332649-bb65-46e6-93b8-9a304b4a4b4e) · 2026-12-21 · [Lean proof](live/side/misere-domination-game/cycle-outcome.lean). SHA-256 `bc27580e35c8e58593a1befb9510fa43fda9e4b611273e900db6e64fd5622036`.

  In the misère domination game starting with no dominated vertices on a cycle of order n ≥ 3, the first player wins exactly when n is 4 or 8, or n ≥ 13 and n is 1 modulo 4. OpenAI Codex and Cinna Davis supplied the written result answering the cycle clause of Brito, Marcilon, Martins and Sampaio’s Question 2. Claude and Claude Opus 5.5 supplied the original Lean formalization. @vincentmele ported ten modules and connected the dominated-set game and cycle adjacency to the repository definitions. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/87688d76ebf33ba230deeafa8865092053bd6bc0/lean/Conjectures/MisereDominationGame.lean)

## The line defeats every proposed eventual period

[Lean statement](../prove2me/missions/planar-subtraction-games/line-has-no-eventual-period.lean) · [Result](../../results/planar-subtraction-games/) · [Theorem graph](https://prove2.me/theorems/01245e3f-1f0f-5a40-8a75-0e8b78dc8386?view=graph) · [Statement sources](../prove2me/missions/planar-subtraction-games/mission.json)

- [@ichxorya](https://prove2.me/submissions/0abdfc84-0123-417e-be4c-2a571313c77d) · 2026-12-17 · [Lean proof](live/side/planar-subtraction-games/line-has-no-eventual-period.lean). SHA-256 `e5e43153f1e9f126ffb1c357af8987ad47692c940bc247ef93499f4e5e1a521b`.

  For NHLOCAL’s 15-move normal-play game, every nonnegative threshold N and positive integer shift s admit y ≥ N with opposite outcomes at (138y+124,y) and (138(y+s)+124,y+s), establishing Larsson–Saha–Yokoo Conjecture 57. NHLOCAL contributed the construction, proof and original Lean 4.19 formalization with OpenAI ChatGPT (GPT-6.2). @ichxorya supplied the Prove2Me Lean proof of nonperiodicity along the ray. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/e0a95d728c13a61baca79ed8c078b89a4937d428/results/planar-subtraction-games/PROOF.md) · [Earlier Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/e0a95d728c13a61baca79ed8c078b89a4937d428/lean/Conjectures/NHLocalPlanar.lean) · [Contribution](https://github.com/1337isnot1337/solved-conjectures/issues/997#issuecomment-7212302602)

## The only unmatchable pair with nonisolated endpoints has one common sole neighbor

[Lean statement](../prove2me/missions/soukup-complementary-graph-product/leaf-obstruction.lean) · [Result](../../results/soukup-complementary-graph-product/) · [Theorem graph](https://prove2.me/theorems/4da159f5-2ff9-537c-8ec8-be81044c1a40?view=graph) · [Statement sources](../prove2me/missions/soukup-complementary-graph-product/mission.json)

- [@ichxorya](https://prove2.me/submissions/e8f956d8-ef96-47ee-af69-390ebe4fafba) · 2026-12-11 · [Lean proof](live/side/soukup-complementary-graph-product/leaf-obstruction.lean). SHA-256 `cb733813cd91f0f2704e93b6bce985623a4f146d289e614049cdb2109a1125da`.

  For every bipartite relation, two distinct nonisolated left vertices cannot be matched to distinct right vertices exactly when their neighborhoods are the same singleton. Cinna Davis’s component lemma, formalized in Lean by @ichxorya and subsequently ported to the shared Lean package by Cinna Davis. [Lean source](https://github.com/prove2me/formalpedia/blob/eee3e402d49b55c0598ee76165c35d003f093b42/envs/0df444a/Solutions/hex_4d/hex_a1/Sol_Prove2MeSoukupMatchingComponents_leaf_obstruction.lean) · [Archived proof](https://github.com/1337isnot1337/solved-conjectures/blob/e0a95d728c13a61baca79ed8c078b89a4937d428/integrations/mission-proofs/leaf_obstruction.lean) · [Shared proof](https://github.com/1337isnot1337/solved-conjectures/blob/d4d2f269779610cfb43d7b2c25455af6687fc8cc/lean/Conjectures/SoukupMatching.lean#L326)

## The original conclusion on the four sizes

[Lean statement](../prove2me/missions/oravcova-sotak/relative-clique-conclusion.lean) · [Result](../../results/oravcova-sotak/) · [Theorem graph](https://prove2.me/theorems/f773086a-9aad-5e3c-a321-98d1a7adf1bd?view=graph) · [Statement sources](../prove2me/missions/oravcova-sotak/mission.json)

- [@vincentmele](https://prove2.me/submissions/bb374e05-0981-4734-96b3-50ad1c4960f9) · 2026-12-20 · [Lean proof](live/side/oravcova-sotak/relative-clique-conclusion.lean). SHA-256 `129694ea6882cf91a89c29b8923c42ccbbc794997f4edd5e7c4da7e5c771c313`.

  Assuming R5–R8, for k from 5 through 8 and any k distinct positive integer distances with gcd 1 whose integer distance graph has chromatic number k+1, the graph contains a k-clique unless the distances are {1,4,5,6,7} or {1,…,2m−1,2m+1,4m} for some positive integer m. @aadrianvv supplied the proof and certificates for Oravcová and Soták’s Conjecture 2.7. OpenAI Codex and Cinna Davis supplied the repository Lean development. @vincentmele ported 28 modules and added the phase-distance, loneliness and spectrum-hypothesis conversions. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/OravcovaSotakClassification.lean)

## The original cubic operator’s exact value and equality cases

[Lean statement](../prove2me/missions/curgus-mascioni-frechet/cubic-example.lean) · [Result](../../results/curgus-mascioni-frechet/) · [Theorem graph](https://prove2.me/theorems/abe9d838-0ab2-5894-b2ad-1679a164dee6?view=graph) · [Statement sources](../prove2me/missions/curgus-mascioni-frechet/mission.json)

- [@vincentmele](https://prove2.me/submissions/51908acd-c8e9-4c36-963e-28a4d20974b1) · 2026-12-24 · [Lean proof](live/side/curgus-mascioni-frechet/cubic-example.lean). SHA-256 `e5f21dc01768309470ec8cc2a9f5e04cb58567de2b0993ffbf54bb7eec795df7`.

  For I + (2/3)D + (2/9)D² − (4/27)D³ the maximum root-matching distance in degrees one through three is 2, attained exactly by nonzero scalar multiples of translates of (X − 1)²(X + 1). Ćurgus and Mascioni supplied the cubic example. Cinna Davis classified the extremizers. @vincentmele ported Cinna Davis’s quadratic Lean results and @FarzanAhmedHossain’s proof of the classification with Claude Opus 5.6. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/f0e1fdd06233e1522bc1eabe91db7e3231e44d9e/lean/Conjectures/CurgusMascioniExtremizer.lean) · [Quadratic case](https://github.com/1337isnot1337/solved-conjectures/blob/6e0c681cee42f7d444cd25e7ed32d37c3be8299d/lean/Conjectures/CurgusMascioniQuadratic.lean)

## The peak count equal to n gives the positive constant

[Lean statement](../prove2me/missions/alexandersson-fuss-catalan/constant-boundary.lean) · [Result](../../results/alexandersson-fuss-catalan/) · [Theorem graph](https://prove2.me/theorems/40b87a1e-42ed-560d-b061-854153575750?view=graph) · [Statement sources](../prove2me/missions/alexandersson-fuss-catalan/mission.json)

- [@jianyq](https://prove2.me/submissions/14328180-5ab7-4a8a-90fa-6656541bdac5) · 2026-12-14 · [Lean proof](live/side/alexandersson-fuss-catalan/constant-boundary.lean). SHA-256 `f6c44f137cdf6dfee8a870f42934f12f075fe2325d5941765186b654c4a6633d`.

  For positive m and n, the NNE enumerator of m-Dyck words with exactly n NE peaks is the constant binomial(mn + 1, n) divided by mn + 1. Ryan Halper gave the earlier general formula for Per Alexandersson’s question. @jianyq proved this boundary case in Lean by compressing NE pairs and counting cyclic cuts. [Source revision](https://github.com/PerAlexandersson/symmetricfunctions.com/commit/3d056f2a6f5e68d69ca614a7a310e4dbc1d6d96f)

## The precise exceptional line

[Lean statement](../prove2me/missions/planar-subtraction-games/power-of-two-line.lean) · [Result](../../results/planar-subtraction-games/) · [Theorem graph](https://prove2.me/theorems/fa6dc651-9bcf-5fdd-868c-82b8298722fe?view=graph) · [Statement sources](../prove2me/missions/planar-subtraction-games/mission.json)

- [@ichxorya](https://prove2.me/submissions/0036df26-cb56-4808-a160-ce579740cff8) · 2026-12-17 · [Lean proof](live/side/planar-subtraction-games/power-of-two-line.lean). SHA-256 `baed406915737ca16fe39a23f60a3082ab75d87fc84ff0e6f1a3786c1b214d68`.

  In NHLOCAL’s fixed 15-move normal-play planar subtraction game, for every nonnegative integer y the player to move at (138y+124,y) wins exactly when y+1 is a power of two. NHLOCAL contributed the construction, proof and original Lean 4.19 formalization with OpenAI ChatGPT (GPT-6.2). @ichxorya supplied the Prove2Me Lean proof of the power-of-two criterion. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/e0a95d728c13a61baca79ed8c078b89a4937d428/results/planar-subtraction-games/PROOF.md) · [Earlier Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/e0a95d728c13a61baca79ed8c078b89a4937d428/lean/Conjectures/NHLocalPlanar.lean) · [Contribution](https://github.com/1337isnot1337/solved-conjectures/issues/997#issuecomment-7212302602)

## The rank-two boundary has a common root

[Lean statement](../prove2me/missions/chow-strict-type-d-interlacing/common-root-rank-two.lean) · [Result](../../results/chow-conjecture/) · [Theorem graph](https://prove2.me/theorems/f3594560-d658-5f08-9244-c6bdea4a3574?view=graph) · [Statement sources](../prove2me/missions/chow-strict-type-d-interlacing/mission.json)

- [@ichxorya](https://prove2.me/submissions/1273cc6b-5bcb-433b-a6db-90d9201f5556) · 2026-12-11 · [Lean proof](live/side/chow-strict-type-d-interlacing/common-root-rank-two.lean). SHA-256 `404aa2c376a82f0b427adff325de7505a453ae7fb9da711c510c4bde40215fe0`.

  The ordinary type-D Eulerian polynomial at rank two is (X + 1)², and the rank-three polynomial also vanishes at −1. @ichxorya counted even-signed permutations by descents in Lean. This is the boundary case in OpenAI Codex and Cinna Davis’s account of Chow’s question. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/chow-conjecture/PROOF.md)

## The same separation after two additions to an accelerated base

[Lean statement](../prove2me/missions/lonely-runner-two-insertions/simultaneous-acceleration.lean) · [Result](../../results/lonely-runner-two-insertions/) · [Theorem graph](https://prove2.me/theorems/1076d4ad-8218-57e7-9526-16218710f46d?view=graph) · [Statement sources](../prove2me/missions/lonely-runner-two-insertions/mission.json)

- [@vincentmele](https://prove2.me/submissions/47d81684-63a8-47ce-b062-bb4358ddc3e2) · 2026-12-20 · [Lean proof](live/side/lonely-runner-two-insertions/simultaneous-acceleration.lean). SHA-256 `651b71e0f3bdd8e7079335cd7d04e75c0a22f4271990576b11bcd84adea0ca21`.

  For every integer p ≥ 3, every Goddyn–Wong simultaneous acceleration of speeds 1 through p−1 satisfying their gcd criterion, and any two positive integer speeds, some time in [1/(p+2), 1/p] gives every speed distance at least 1/(p+2) from the nearest integer. L. Goddyn and E. Wong supplied the tight base family and gcd criterion. OpenAI Codex and Cinna Davis supplied the insertion result and repository Lean development. @vincentmele ported 26 modules and added the phase-distance equivalence and final theorem. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/LonelinessTwoInsertionsAccelerations.lean)

## The sharp example on nineteen sheets

[Lean statement](../prove2me/missions/erdos-gyarfas-abelian-covers/sharp-nineteen-sheets.lean) · [Result](../../results/erdos-gyarfas-abelian-covers/) · [Theorem graph](https://prove2.me/theorems/f4f89355-d974-5cb3-a869-bf598aac45ba?view=graph) · [Statement sources](../prove2me/missions/erdos-gyarfas-abelian-covers/mission.json)

- [@kaiyue](https://prove2.me/submissions/28d89ec9-fb6d-45e5-a189-950cc9225b71) · 2026-12-14 · [Lean proof](live/side/erdos-gyarfas-abelian-covers/sharp-nineteen-sheets.lean). SHA-256 `7b133126b2dc306e86f7e9b4ad106aa2d47d7f6ba17038b5326637f1b5c24766`.

  Subdividing one edge of K₄ gives a graph with a connected 19-sheeted cyclic cover that has no simple cycle of length 4, 8 or 16. @kaiyue formalized the 95-vertex sharpness example with the same chord labels 1, 8 and 0 as in the written proof by OpenAI Codex and Cinna Davis. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/e49bb6a86efa055e651889efa5dfa95317ba8efb/results/erdos-gyarfas-abelian-covers/PROOF.md#sharpness)

## The strict gap persists across the explicit interval

[Lean statement](../prove2me/missions/han-sabag-kostina-hassibi/open-gain-family.lean) · [Result](../../results/han-sabag-kostina-hassibi/) · [Theorem graph](https://prove2.me/theorems/a92ba9e6-9ebb-5708-93db-104ffd3bd754?view=graph) · [Statement sources](../prove2me/missions/han-sabag-kostina-hassibi/mission.json)

- [@ichxorya](https://prove2.me/submissions/4ac155a4-7452-4446-9017-cd8a61eb94d3) · 2026-12-11 · [Lean proof](live/side/han-sabag-kostina-hassibi/open-gain-family.lean). SHA-256 `15a2a5c7e79895ba7347290885fb341d7184b860d71cadb249a5da44a8d1d24d`.

  For every positive h with 1360/567 < h² < 4675/1296, stable parameters (4/5,3/5) and gains (h,1), the specified dense encoder with powers (73/(27h²),3/17) is feasible and beats the infimum over feasible encoders with exactly one nonzero entry per column. @ichxorya formalized the open-gain family of Cinna Davis’s two-mode counterexample. Jin, Li, Hara and Chen’s earlier construction already implies the general disproof. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/e0a95d728c13a61baca79ed8c078b89a4937d428/results/han-sabag-kostina-hassibi/PROOF.md)

## The strictly discrepant residue subclass

[Lean statement](../prove2me/missions/distance-graph-gap-7/infinite-disagreement.lean) · [Result](../../results/distance-graph-densities/) · [Theorem graph](https://prove2.me/theorems/f38e7f3f-346e-5975-8ff6-654785e43763?view=graph) · [Statement sources](../prove2me/missions/distance-graph-gap-7/mission.json)

- [@vincentmele](https://prove2.me/submissions/143bd4bb-8752-4420-a0d0-ace47537468b) · 2026-12-20 · [Lean proof](live/side/distance-graph-gap-7/infinite-disagreement.lean). SHA-256 `e7b5bc6f9fba0a8873719bd5094bb514ed4847db4be84cd33de2d93c11f2c9be`.

  For k ≥ 50 congruent to 5 modulo 9, the prediction in Carraher et al.’s Conjecture 39 exceeds the maximal upper density of integer sets avoiding differences 1, k and k + 7 by exactly (k − 41)/(9(k + 1)(k + 8)). OpenAI Codex and Cinna Davis proved and formalized the density formulas. @vincentmele ported the Lean proof and showed that the two definitions of packing density agree. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/a7b1ca1a96abc67e1dbc6c547629409c25ad2964/lean/Conjectures/ThreeDistanceGraphCounterexamples.lean)

## The threshold stays sharp across semigroups at each fixed generator count

[Lean statement](../prove2me/missions/almiron-moyano-wilf-module-questions/uniform-at-generator-count.lean) · [Result](../../results/almiron-moyano-wilf-module-questions/) · [Theorem graph](https://prove2.me/theorems/7e4e0461-a4e9-5833-a1d5-043045715404?view=graph) · [Statement sources](../prove2me/missions/almiron-moyano-wilf-module-questions/mission.json)

- [@kaiyue](https://prove2.me/submissions/6d1c387f-d03c-46d6-8cab-be158da5bce4) · 2026-12-14 · [Lean proof](live/side/almiron-moyano-wilf-module-questions/uniform-at-generator-count.lean). SHA-256 `033965123cce904fd9927b00de4193007684b52f9410b2369ebdb4bda7b390eb`.

  For m ≥ 2 and 1 ≤ r ≤ m, the least positive k making the Wilf value nonnegative for every normalized module with r minimal generators over every numerical semigroup of multiplicity m is m. OpenAI Codex and Cinna Davis gave the uniform threshold argument for Almirón and Moyano-Fernández’s question. @kaiyue formalized this case using semigroups containing every integer from m² onward. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/almiron-moyano-wilf-module-questions/MODULE-THRESHOLDS.md)

## Uniform asymptotic occupancy lower bound

[Lean statement](../prove2me/missions/hard-core-average-degree-occupancy/uniform-asymptotic.lean) · [Result](../../results/buys-van-den-heuvel-kang-occupancy/) · [Theorem graph](https://prove2.me/theorems/1da82032-1e12-5ed9-bba0-1b98470e0427?view=graph) · [Statement sources](../prove2me/missions/hard-core-average-degree-occupancy/mission.json)

- [@vincentmele](https://prove2.me/submissions/2d7aae10-ca1b-4f93-8d89-c310f7a64414) · 2026-12-24 · [Lean proof](live/side/hard-core-average-degree-occupancy/uniform-asymptotic.lean). SHA-256 `e5afc8553476f273f85b2f9387a05d6f989020e4a7e2e9af96e827226ae8da50`.

  For every ε > 0 there is M > 0 such that every finite nonempty triangle-free graph of average degree d has hard-core occupancy at least (1−ε)log(td)/d whenever 0 < t ≤ 1 and td ≥ M, including Conjecture 12 at t = 1. Cinna Davis recorded the asymptotic result. WadeDavis and OpenAI Codex reconstructed the proof and developed the pointwise extension with a collaborating reviewer. @vincentmele ported the repository’s Lean proofs by Claude Opus 5.5 and Claude Opus 5.6. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/aa8251e6070c385403d669674be14430d666ef68/lean/Conjectures/BuysOccupancyAsymptotic.lean) · [Lambert bound](https://github.com/1337isnot1337/solved-conjectures/blob/4c876e9873ae51a4802c4c5e3f9b326839586d33/lean/Conjectures/BuysOccupancyLambert.lean)

## Uniform lower and upper general-position density bounds

[Lean statement](../prove2me/missions/permutation-digraph-general-position/density-bounds.lean) · [Result](../../results/permutation-digraph-general-position/) · [Theorem graph](https://prove2.me/theorems/122575f5-52c4-5ddd-b935-356019fb0963?view=graph) · [Statement sources](../prove2me/missions/permutation-digraph-general-position/mission.json)

- [@ichxorya](https://prove2.me/submissions/a41c4acf-ef8d-48c4-a7eb-d7749dfc6e4d) · 2026-12-16 · [Lean proof](live/side/permutation-digraph-general-position/density-bounds.lean). SHA-256 `9ad3d34bc13e53fed32d860e5439bcc9f4a9d17098f3891acdb09b5323f072bd`.

  For every k ≥ 3 and d ≥ 2k, the maximum general-position fraction of injective length-k words on k+d symbols, with arcs shifting left and appending an unused symbol, lies between 2/(3ek) and 2/(2k+1), inclusive. OpenAI Codex and Cinna Davis supplied the written bounds for the permutation digraph problem of Chandran and collaborators. @ichxorya formalized both density bounds in Lean. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/permutation-digraph-general-position/PROOF.md)

## Weighted selection with a path capacity equals the edge-label optimum

[Lean statement](../prove2me/missions/general-position-oriented-trees/weighted-edge-labels.lean) · [Result](../../results/general-position-oriented-trees/) · [Theorem graph](https://prove2.me/theorems/526a41c8-ae0a-5124-87c2-c686920f2470?view=graph) · [Statement sources](../prove2me/missions/general-position-oriented-trees/mission.json)

- [@ichxorya](https://prove2.me/submissions/b38c11b8-cc08-4879-8459-1daad1227170) · 2026-12-16 · [Lean proof](live/side/general-position-oriented-trees/weighted-edge-labels.lean). SHA-256 `30348f5bfe49fe8df245401f4f02c783bd5dbfd00ce90a48b2a87b578843da85`.

  For every orientation of a finite tree, every integer k at least one and arbitrary real vertex weights, the maximum weight of a set meeting each directed path at most k times equals the maximum weighted sum of label differences with 0 ≤ a ≤ b ≤ k, b−a ≤ 1 and b(u) ≤ a(v) on each arc u→v. @ichxorya formalized Cinna Davis’s written edge-label argument. The shared Lean package already ports this submission to Lean 4.35. [Lean source](https://github.com/prove2me/formalpedia/blob/9486ba4ce0ddd840ee9b40d13080bb2d2ff1913e/envs/0df444a/Solutions/hex_52/hex_6a/Sol_Prove2MeOrientedTreeGP_weighted_edge_labels.lean)
