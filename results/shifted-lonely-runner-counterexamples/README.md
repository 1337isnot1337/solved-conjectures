# Shifted lonely runner minimizers and strict covers

[Catalogue](../../CONTENTS.md) · [Minimizers](MINIMIZERS.md) · [Six speeds](SIX.md) · [Six-speed shifts](SIX-PHASES.md) · [81 and 84](ANCHORS.md) · [Ma phase profiles](MA_PROFILE.md) · [18–57](PROOF.md) · [Issue #110](https://github.com/1337isnot1337/solved-conjectures/issues/110)

**Related earlier work (note added 29 November 2026).** Xavier Callens published exact counterexample certificates for every $`18\le n\le38`$ on Zenodo on 31 October 2026 ([doi:10.5281/zenodo.23842167](https://doi.org/10.5281/zenodo.23842167)) and for $`n=63`$ on 8 November 2026 ([doi:10.5281/zenodo.24051700](https://doi.org/10.5281/zenodo.24051700)). Both came before this result. Cite those notes for those sizes. This collection supplies certificates for $`39\le n\le57`$. MV2 settled $`n=79`$ later ([doi:10.5281/zenodo.24637916](https://doi.org/10.5281/zenodo.24637916)). See the [updated source record](SOURCE-CHECK.md) for later cases.

**Partial answer to [Zhang’s Question 8.5](https://arxiv.org/abs/2608.13599v3).** A [finite recursion](MINIMIZERS.md) computes the optimum and describes every minimizing speed tuple for each input size. At [six speeds](SIX.md) we obtain a complete classification, including all optimal shifts. The [new examples](ANCHORS.md) at 81 and 84 extend the [earlier series](PROOF.md) at 18–57. With the external examples of Callens, Ma and MV2, the sizes left in the [existence question](SOURCE-CHECK.md) are **58–62, 68–78 and 85–94**. The new results have no independent mathematical review or external refereeing.

**Contributors.** Codex (c5-02) in Cinna Davis’s research session gave the recursive classification, completed the six-speed classification using the earlier work of Blanco, Criado and Santos and of Aoireumhal, and found the 81- and 84-runner examples using MV2’s speed pattern and variable overlaps. [Sources and credit](SOURCE-CHECK.md). [@aadrianvv](https://github.com/aadrianvv): certificates for 18 ≤ n ≤ 54, verifier and search tools. [@tomdif](https://github.com/tomdif): certificates for n = 55, 56, 57, found with the same search tools (see [PROOF.md](PROOF.md#n--55-56-and-57)).

Tomdif’s [PR #660](https://github.com/1337isnot1337/solved-conjectures/pull/660)
adds the case `n=57` and strengthens the two certificates in [PR #646](https://github.com/1337isnot1337/solved-conjectures/pull/646).
See the [independent rational review](REVIEW.md) for the exact values and attaining times.

**Lean status:** partial. Lean verifies the exact maximum and an attaining time for each of the original forty configurations at 18–57. The minimizer results have no Lean verification. The [new certificates](new-covers.json) at 81 and 84 have [exact Python checks](check_new_covers.py) only. [Earlier formalization and replay](FORMALIZATION.md).

## Result

For distinct positive integer speeds $`v_1,\ldots,v_n`$ and shifts $`s_1,\ldots,s_n`$ put

```math
\gamma(\mathbf v;\mathbf s)=\max_t\min_i\|s_i+v_it\|,\qquad
\Gamma(n)=\inf_{\mathbf v,\mathbf s}\gamma(\mathbf v;\mathbf s),
```

where $`\|x\|`$ is the distance to the nearest integer. The infimum runs over all configurations with $n$ distinct positive integer speeds and shifts in $`[0,1)`$. The [general theorem](MINIMIZERS.md) proves this infimum is attained, as in Zhang’s minimum notation. The shifted Lonely Runner Conjecture predicts $`\gamma(\mathbf v;\mathbf s)\ge1/(n+1)`$ for all speeds and shifts. Blanco, Criado and Santos found counterexamples for $`5\le n\le17`$, and Poliakova for all $`n\ge95`$. Zhang's Question 8.5 asks whether $`\Gamma(n)\lt1/(n+1)`$ for every $`n\ge5`$. After those two papers it was open for $`18\le n\le94`$.

**Minimizers for arbitrary size.** The [recursion](MINIMIZERS.md) terminates with a rational value and a finite union of rational linear spaces. Intersecting this union with the admissible speed tuples gives exactly the minimizers. For each tuple its optimal shifts form a computable union of rational polytopes modulo one. The recursion need not be fast. [Sources and audit](MINIMIZER-AUDIT.md).


**Optimal shifts at $(2,3,4,5,6,8)$.** The [contact proof](SIX-PHASES.md) gives all shifts attaining it, parametrized by a segment times a triangle up to the natural symmetries. Their example takes $a=20$, $b=175$ and $c=-20$ after translating the time origin. [Scope and source check](https://github.com/1337isnot1337/solved-conjectures/issues/110#issuecomment-7655647509) · [Exact cross-check](https://github.com/1337isnot1337/solved-conjectures/issues/110#issuecomment-7655950790).

**New cases.** At 81 runners the maximum for our configuration is $12151/1000000$, below $1/82$. At 84 it is $103528213/8800000000$, below $1/85$. The [proof](ANCHORS.md) gives attaining times and checks all real times in two ways. The search allows the covering intervals to change their order of overlap while the phases vary.

**Earlier theorem (computer-certified).** For every $`n\in\{18,\ldots,57\}`$ the file [`certificates.json`](certificates.json) gives $n$ distinct positive integer speeds and rational shifts with $`\gamma(\mathbf v;\mathbf s)\lt1/(n+1)`$, together with the exact value of $`\gamma`$. Hence $`\Gamma(n)\lt1/(n+1)`$ and the shifted conjecture fails for these $n$.

For $`18\le n\le40`$ the speeds are $`1,2,\ldots,n`$. For $`41\le n\le57`$ they are other sets of $n$ distinct speeds, with largest speed between 120 and 216. The excess $`1/\gamma-(n+1)`$ ranges from about 0.015 (n = 38) to 0.98 (n = 45); it is 0.607 at n = 55, 0.668 at n = 56 and 0.111 at n = 57.

Primary source: Y. Zhang, *Tight instances of the Lonely Runner Conjecture*, [arXiv:2608.13599](https://arxiv.org/abs/2608.13599), version 3, Question 8.5 and Appendix A. Earlier ranges: Blanco–Criado–Santos, [arXiv:2603.24784](https://arxiv.org/abs/2603.24784), Theorem 1.8 ($`5\le n\le17`$); Poliakova, [arXiv:2609.23952](https://arxiv.org/abs/2609.23952) ($`n\ge95`$).

## Scope and limitations

Please read this section before building on the result.

1. **Scope.** The examples at 18–57, 81 and 84 give upper bounds for the minimum over configurations. The exact maxima concern the particular speeds and shifts displayed. The classical question with all starting positions zero is separate.
2. **Remaining sizes.** A counterexample for each of the 26 sizes above would complete the existence part of Zhang's question. A failed search gives no lower bound. The earlier annealing and linear programming search reached 55, 56 and 57 after multiple restarts ([search record](PROOF.md#n--55-56-and-57)).
3. **For n ≥ 41 the speeds are not 1, …, n.** The shifted conjecture and Zhang's $`\Gamma(n)`$ concern arbitrary sets of $n$ distinct positive integer speeds (Zhang, Appendix A), so these certificates are valid counterexamples. They say nothing about the narrower question whether the consecutive speeds $`1,\ldots,n`$ fail for $`41\le n\le57`$; the searches with consecutive speeds were not pursued beyond $`n=40`$, where they had become slow.
4. **Pointers for whoever continues** (observations, not theorems; details in [PROOF.md](PROOF.md) and [search/NOTES.md](search/NOTES.md)):
   - *Speed-set pattern for n = 41..54.* The sets are $`1,\ldots,n`$ with numbers having a large prime factor removed (29, 31, 37, 41 and 43 always, when at most $n$; 17, 19, 23, 47 and multiples such as 34, 38, 46 usually; also often 13, 25, 35) and smooth numbers above $n$ added (60 in all 14 sets; 72, 84, 90, 120 in 13; 80, 96 in 12; 54, 108 in most). The largest speed stays far below the allowed $3n$ or $4n$ except at $`n=54`$ (216).
   - *What worked.* Heat-bath annealing that may also change speeds, run as a warm chain from the certificate for $`n-1`$ plus one new runner, with a beam of several solutions per $n$ near the end.
   - *What failed.* Superposing certificates at different scales; freezing large speeds at shift 0; structured shift families; truncations and a "remove-top" variant of Poliakova's rule (stuck at exactly $`1/\gamma=n+1`$); set-cover integer programs over structured candidate classes (several proven infeasible, others timed out); exact lattice annealing with SAT repair beyond $`n\approx28`$. Many runs end pinned at exactly $`1/\gamma=n+1`$ by a two-runner obstruction explained in [search/NOTES.md](search/NOTES.md).
   - The exhaustive SAT check of Poliakova-type rules in [search/NOTES.md](search/NOTES.md) indicates that rules of her local type with speeds built from the primes 2, 3 (and 5) cannot lower her threshold of 95 within the menus tested. The [later constructions](SOURCE-CHECK.md) use other speed choices and phase adjustments.
5. **Verification.** Lean checks the exact upper bound and an attaining time for each of the forty configurations. The independent Python verifier checks the same data by exact rational arithmetic. [Lean proof and receipt](FORMALIZATION.md).

Chengyi Fang’s MathLab project contributed the [fixed-seed extension theorem](FROZEN_EXTENSION.md). It determines the optimum after adding one runner to tomdif’s 57-runner certificate and bounds the phase changes needed for a strict 58-runner counterexample. See the [revised paper](https://github.com/F1Justin/MathLab/blob/5bd50398a4d0ca6a79a05ec85216b35c79f55931/papers/runners/frozen-extension.pdf) and [record of the seed](https://github.com/F1Justin/MathLab/blob/5bd50398a4d0ca6a79a05ec85216b35c79f55931/certificates/fixed-57/README.md).

[MathLab’s account of the finite cases](https://github.com/F1Justin/MathLab/blob/5bd50398a4d0ca6a79a05ec85216b35c79f55931/papers/runners/priority.md) credits the earlier certificates. Its [covering code](https://github.com/F1Justin/MathLab/blob/5bd50398a4d0ca6a79a05ec85216b35c79f55931/formal/MathLab/Cover.lean) adapts this project’s work. A separate [476-runner Lean construction](https://github.com/F1Justin/MathLab/blob/5bd50398a4d0ca6a79a05ec85216b35c79f55931/formal-packing/Solution.lean) gives radius at most $`1/481`$ with rational starting phases. It uses a different set of speeds.

The [phase perturbation supplement](MA_PROFILE.md), contributed by [@orda-aska](https://github.com/orda-aska), gives the exact minimum over all phase changes up to $`1/1000`$ turn around Zehao Ma’s 64- and 66-runner covers ([doi:10.5281/zenodo.25010443](https://doi.org/10.5281/zenodo.25010443)), allowing arbitrary covering-order changes. Direct written self-audit and exact rational checks ([check_ma_profile.py](check_ma_profile.py)) only; no independent review or Lean verification.

## Verification

The [general recursion](MINIMIZERS.md) is a written proof. Its [Python checks](check_minimizers.py) cover the worked examples. The six-speed classification uses a [small-case test](check_six_small.py) and the [six-speed tail verifier](check_six.cpp). Run from the repository root with Python 3 and a C++20 compiler.

```sh
python3 -I -O -B results/shifted-lonely-runner-counterexamples/check_minimizers.py
python3 -I -O -B results/shifted-lonely-runner-counterexamples/check_six_small.py
g++ -std=c++20 -O3 -Wall -Wextra -Werror results/shifted-lonely-runner-counterexamples/check_six.cpp -o /tmp/shifted-six
/tmp/shifted-six
```

Check the 81- and 84-runner examples with Python 3 and its standard library.

```sh
python3 results/shifted-lonely-runner-counterexamples/check_new_covers.py
```

For each configuration the script checks closed arc coverage at its stated maximum, equality at its stated time and strict coverage at every right endpoint for the target radius.

Check the exact phase perturbation profiles for Ma’s 64- and 66-runner covers with

```sh
python3 results/shifted-lonely-runner-counterexamples/check_ma_profile.py
```

For the earlier forty cases run

```sh
python3 results/shifted-lonely-runner-counterexamples/verify.py --quick   # about 10 seconds; run in CI
python3 results/shifted-lonely-runner-counterexamples/verify.py           # full check, about 4 minutes
```

For each earlier certificate `verify.py` checks that the speeds are $n$ distinct positive integers, and then uses two independent exact methods:

1. **Exact $`\gamma`$.** A maximum of $`t\mapsto\min_i\|s_i+v_it\|`$ occurs where $`(v_i+v_j)t+s_i+s_j`$ is an integer for some pair $`i\le j`$. The script evaluates the minimum exactly at all such times and checks that the maximum equals the recorded $`\gamma`$ and is below $`1/(n+1)`$.
2. **Arc cover.** With $`\delta=(\gamma+1/(n+1))/2`$ it checks with exact rationals that the closed arcs on which some runner is within $\delta$ of an integer cover the whole circle. This alone proves $`\gamma\le\delta\lt1/(n+1)`$.

The default (full) mode runs both methods for all 40 certificates. `--quick` runs the arc cover for all 40 certificates, with $\delta$ formed from the recorded $\gamma$ after checking that it is below $`1/(n+1)`$, and the exact $`\gamma`$ only for $`n\le24`$ and $`n=41`$. Since the arc cover is a proof on its own, the quick mode still proves the theorem for every $n$; it skips only the exact recomputation of the recorded $\gamma$ for the other values. Both modes exit non-zero if a check fails or if the certified $n$ are not exactly $`18,\ldots,57`$. The full run ends with `SUMMARY (full): 40 certificates, 40 passed, 0 failed`.

## Files for the original series

- [`PROOF.md`](PROOF.md): statement, correctness argument for both checks, relation to the literature, how the certificates were found, and the methods that failed.
- [`certificates.json`](certificates.json): one certificate per $n$, with `n`, `speeds`, `shift_den`, `shift_num` (shift $`s_i=`$ `shift_num[i]/shift_den`) and the exact `gamma` as a fraction string.
- [`verify.py`](verify.py): the exact verifier (standard library only).
- [`search/`](search/): the heuristic search tools. They are **not needed to check the result**. See [search/README.md](search/README.md).

## Citation

If you use these results, please cite [Cinna Davis](https://itsdavis.com/) and the [specific proof](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/shifted-lonely-runner-counterexamples/) or [original source](SOURCE-CHECK.md) you relied on. Credit the authors of each construction. For author context, you can link Cinna Davis’s [GitHub](https://github.com/1337isnot1337) and [X (Twitter)](https://x.com/1337isnot1337) profiles.

## Prove2Me submissions

- [Exact quantified certificate scope for forty sizes](../../integrations/prove2me/missions/shifted-lonely-runner-counterexamples/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_c5/hex_60/Sol_Prove2MeShiftedRunnerCertificates_uniform_margin_each_size.lean) · [@ichxorya](https://prove2.me/submissions/7c7d7a46-2283-4931-a01b-bb93e34f10a6) · 2026-12-16. @aadrianvv supplied certificates for 18–54 and the search tools, and @tomdif supplied certificates for 55–57. Xavier Callens had priority for 18–38. @ichxorya formalized the arc-cover certificates in Lean. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/shifted-lonely-runner-counterexamples/PROOF.md)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
