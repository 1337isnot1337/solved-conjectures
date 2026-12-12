# A density theorem allowing crossing divisibility patterns

[Proof](common.md) · [Finite checks](check_common.py) · [Existing partial results](../README.md) · [Issue 1487](https://github.com/1337isnot1337/solved-conjectures/issues/1487)

For a reciprocal relation, record the positions divisible by each prime power. Fix $P$. We prove uniform removal of large prime splits when, for primes above $P$, all marks that contain at least two positions and omit at least two positions share one position. The position may depend on the tuple. This includes crossing configurations for which the [tree proof](../tree-removal.md) does not apply.

The limiting extremal density exists if the prohibition includes exactly the union of this class and the compatible class, at every length. Any failure of ordinary convergence for the original problem must involve linearly many disjoint relations outside both classes. The unrestricted limit and the value of the finite divisor infimum remain unresolved in this work.

## Sources and scope

[Erdős and Graham, printed p. 37](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=33) ask about the maximum size of a set with no reciprocal equal to a sum of at least two others. We use the distinct-denominator formulation in [Erdős 301](https://www.erdosproblems.com/301). [Della Pietra](https://github.com/donalddellapietra/erdos-301-proof#what-this-settles-and-what-it-does-not) asks whether the infimum of the finite fiber bounds is the true density. His improvement over one half, [Wang's bound](https://doi.org/10.5281/zenodo.20404609) and the [later numerical work](https://doi.org/10.5281/zenodo.24413618) address quantitative bounds. The [two-summand estimate](https://hexagonmath.org/pdf/2611.00752v1) concerns Erdős 302. The common-position case is part of the all-length question.

We use the [earlier upper-limit and fiber argument](../proof.md) and [regularity and compatible removal](../tree-removal.md) from this project. The additional argument uses the rank of logarithmic constraints on comparable divisors, with a separate sieve when the projections have rank one. For background on divisor concentration and subspaces of the binary cube see [Ford, Green and Koukoulopoulos](https://arxiv.org/abs/1908.00378). No general theorem from that work is needed here.

### Literature check of 12 December 2026

I reviewed the [previous search record](../tree-audit.md), the primary text, [discussion](https://www.erdosproblems.com/forum/thread/301), [claim list](https://www.erdosproblems.com/forum/thread/301/proof-claims), [community summary](https://erdosproblems.ai/wiki/problems/unit_fractions/E0301) and [OEIS A390394](https://oeis.org/A390394). I searched by problem and sequence number, unit-fraction-free and reciprocal-sum-free sets, all-length density, divisor bounds, proportional denominators, split conditions and close divisors. I found no earlier solution of the unrestricted convergence question or this common-position extension.

The refresh used both catalogues, GitHub issue and PR searches, DataCite including Zenodo, ResearchGate, figshare and Valency, arXiv, Hexagon, Palomar, aiXiv, Erdős Problem a Day, the OpenAI and MathDiscoveries lists, the Omega tracker, Principia Math, Lee Marshall's records, Formal Conjectures and Mathlib. For the remaining registries and personal proof repositories I also used the linked same-day searches. Some checks used indexes or saved source snapshots. A Formal Conjectures PR supplies the statement. The Ulam path was unavailable and a citation request was rate limited. This bounded search cannot exclude an unindexed solution.

## Reproduction

Run `python3 research/erdos-301-density/crossing/check_common.py` from the repository root with assertions enabled. The checks reuse the [enumerator in the tree work](../check_trees.py), reconstruct the data in the new proof, check binary incidence ranks and verify numerical margins with rational inequalities. The asymptotic argument is written.

Developed for Cinna Davis's project by OpenAI Codex. Author checks only. No independent review, external refereeing or Lean verification is claimed.
