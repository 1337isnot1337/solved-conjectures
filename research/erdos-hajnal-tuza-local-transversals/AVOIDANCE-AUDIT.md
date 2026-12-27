# Scope and checks for the two-pair bound

[Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-hajnal-tuza-local-transversals/AVOIDANCE.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1019)

## Statement

The proof gives $`T(r)\le\lceil1500r/7501\rceil`$ for every $`r\ge3`$ under the original span condition. It does not show $`T(r)=1+\lfloor3r/16\rfloor`$ or determine the limiting coefficient. We count no solution of the open problem here.

The source is Erdős, Hajnal and Tuza, [Local constraints ensuring small representing sets](https://doi.org/10.1016/0097-3165%2891%2990074-Q), JCTA 58 (1991), 78–84. I checked the publisher abstract, the [problem record](https://erdosproblemaday.com/problem/616), the [working report](https://erdosproblemaday.com/report/616), the [bibliographic record](https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0616/claims/1991_09_01_erdos_hajnal_tuza) and the [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/616.lean). I could not read the main problem page or its forum through the search service. For nonempty induced subfamilies the single-point cover condition is equivalent to the span formulation. In one direction take the union as the inducing set. In the other use all edges in the inducing set.

## Comparison

The [earlier project estimate](https://itsdavis.com/solved-conjectures/results/erdos-616-local-transversals/) improves the leading denominator 5 by $`10^{-8}`$ and includes a Lean proof. The subsequent [López estimate](https://github.com/Javilop/erdos-616-local-transversals), [Roldan series](https://github.com/nanolabs-studio/erdos-616-series-and-bound), [Roldan refinement](https://erdosproblemaday.com/submission/u4ce6j) and [Montero estimate](https://github.com/mocca95/erdos-616-local-transversals) all give partial bounds. The last two give respectively $`\lceil(6896r+1008)/34481\rceil`$ and $`\lceil5500(r+2)/27501\rceil`$. I used the written arguments and reports without rerunning external formalizations.

The [December 26 handoff](https://github.com/1337isnot1337/solved-conjectures/issues/1019#issuecomment-8088006112) led to a project manuscript deriving $`\lceil2200r/11001\rceil`$. Its corrected version has SHA-256 `93237e6c9d4ba58140ea38b2590a1d547842a95d189fe5987c8d7f59344221f3`. It addresses the points of the original pair missed by both responses, a term needed on the second half of a split. The new proof retains that charge in (13). It selects the supporting pairs before the units and compares two almost complementary partitions directly. The improved bound is strictly smaller before rounding and can differ after rounding, for instance at rank 15002. A [finite recurrence submitted elsewhere](https://github.com/asieke/open-math-agents/blob/43d924714b691d5f3cb0fc47d44ac383b4f922c1/proofs/Erdos616.erdos_616.lean) is a different approach and does not by itself imply these estimates.

On 27 December 2026 I compared the project branches, open and closed issues and pull requests, indexed papers, citing records, preprint and code searches, problem submissions and author repositories. The searches included the title, author combinations, problem number, span, upper bound and newer coefficients. I checked the archived Principia records, Omega problem files, Mathlib and shared filename lists. Some filename lists are incomplete. The OpenAlex citation search was rate limited. The Semantic Scholar response covered ten citations. I found no matching or stronger all-rank bound in this search. This is a bounded check, with no claim of exhaustive priority.

## Review

The written proof has SHA-256 `3a369c8231b2bf38991f28afb7eea6c0f2bac6b2074e15c85ff2c10e0b4af3a1`. Three separate Codex sessions reviewed this version on 27 December. Each took the preceding sections as inputs.

* Sections 1–3. The reviewer checked the use of a third edge for large intersections, the signed conditioning on distinct draws, the selection of blocks and all three cases of (10). The special-case score before rounding is 1337.49.
* Section 4. The reviewer checked the asymmetric choice of the second response, both direct deficits, the transfer to the common unit and the oversized cases. The bounds before rounding in the two total deficits are 12.01 and 22.015 on the coefficient of $`\delta`$. The reviewer also checked the separate argument for $`s=1,\delta=0`$.
* Sections 5–7. The reviewer checked that the two tests in (18) use a single restricted completion, that the same-direction comparison needs only one large split, the half-size rounding, and the multiplicities of the exterior hits. The exact coefficient of $`\delta`$ in Section 7 after absorbing $`48n\delta`$ into $`B`$ is 145.18. The stated 160.18 is a valid upper bound.

The reviewers reported no blocking gap. There has been no independent human review or Lean verification of this bound.

## Reproduction

The supplementary [Python checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-hajnal-tuza-local-transversals/check_avoidance.py) uses only the standard library. Run it under Python 3 with assertions enabled. It checks selected rational coefficients and enumerates small allocations of the common unit. The proof does not rely on a finite search.

On 27 December the single-threaded run passed the rational coefficient checks and checked 180,464 block allocation profiles. The SHA-256 of the checker was `f7edc77f9c83fa0255b5ee734df86cfe107208e6b8d2a54cf9646689b6c57acf`.
