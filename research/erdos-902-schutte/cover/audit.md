# Scope, sources and proof audit

[Result](README.md) · [Ordered reductions](cuts.md) · [Spanning lemma](spanning.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1428)

## Scope

The result excludes all linear binary ranks for Schütte's property
in reversal representations, and all linear binary ranks for the
two-sided bipartite incidence matrix. This grows out of the
[earlier rank obstruction](../RANK.md). The comparison with quadratic
rank explains how far the obstruction could go. We make no priority
claim for that random construction. The results give no new lower
bound here for the unrestricted number of vertices. The
[entropy bound](../ENTROPY.md) still applies without a representation
hypothesis.

## Literature and identity check, 12 December 2026

- [Erdős (1963), pp. 220–223](https://users.renyi.hu/~p_erdos/1963-08.pdf#page=2) asks for the minimum order. [Mukunda, version 1](https://github.com/Vittal-Mukunda/erdos-902-schutte/blob/schutte-paper-v1/paper/schutte_lower_bounds.pdf) develops the lower bound for both tournament settings. [Borowiecki, Grytczuk, Hałuszczak and Tuza](https://doi.org/10.1017/S0963548303005674) introduce the two-team problem. I compared the latter at abstract level.
- [Alon et al. on inversions](https://people.maths.ox.ac.uk/scott/Papers/invertibility.pdf) use binary rank to count inversions. [Jeffries](https://arxiv.org/abs/2604.08790) considers sets of tournaments. The [majority](https://arxiv.org/abs/2607.23148) and [fractional dichromatic number](https://arxiv.org/abs/2609.35186) results involve other parameters. The [arithmetic enumeration](https://github.com/lefttosolve2/open-math-agents/pull/263678) does not give the growth rate. The [inversion-critical project](https://github.com/mathdiscoveries/inversion-critical-tournaments) addresses critical obstructions.
- The additive inputs are [Ben-Sasson, Lovett and Zewi, Lemma 2.1](https://arxiv.org/pdf/1111.5884v1#page=6) and [Gowers, Green, Manners and Tao, Theorem 1.2](https://arxiv.org/pdf/2311.05762v2#page=2). The proof uses a large constant in the general form of the first lemma. Its special case with bias threshold exponential in the negative square root would be insufficient in our argument.
- I searched Schütte, Erdős 902, paradoxical tournaments, common dominators, domination number, team versions, reversal and binary rank, inversion number, the source authors and identifiers. I also looked for approximate duality and simultaneous spanning. The [claim](https://github.com/1337isnot1337/solved-conjectures/issues/1428#issuecomment-7650832398) records the venue screen and its limits. I followed up on rank and inversion terminology in the branch and issue history, paper and preprint indexes, Crossref, DataCite, project snapshots, formal libraries and personal proof repositories. On main `8b9b4119d` and research through `b477e801e` I found the earlier linear rank bound here. The dice scheduling results and Sonntag–Teichert address other questions. I did not find the superlinear conclusion in this bounded search.

## Self-audit

1. The large spectrum argument applies to the set of frequencies of **one sign**. Its large constant-sign rectangle constrains a whole high-codimension affine flat of the original set. The proof uses the codimension condition on the original set and pads both spaces only for the external theorem.
2. The code has few columns compared with the ambient dimension. Maps whose image has a basis of large coefficients are counted by those bases. For all other maps one missing hyperplane suffices. The average over random columns in the second-moment estimate for a single coefficient is taken before imposing minimum distance.
3. At each ordered split, the two projected direction spaces may have different lifts. Only their intersection **in the quotient** is used. A correction lifted on one side can differ from the other lift by an earlier vector. The residuals are handled separately for each cut pattern. All basis costs in the tail are shared between these patterns.
4. The order of limits matters. The early prefix is fixed before choosing the longer one, which in turn is fixed before taking the ambient dimension large. The proof needs no uniform positive lower bound on the spread parameters across all steps.
5. The restricted bilinear form can have a radical even when the full form is nondegenerate. The probes in the proof eliminate precisely the ineligible types that could prevent selecting corrected representatives. In the ordinary case, ordering within classes is retained. In the bipartite case the radical splits between the summands. All targets in the bipartite conclusion lie on a **single** team.

This is a written argument with no independent review or Lean verification.
