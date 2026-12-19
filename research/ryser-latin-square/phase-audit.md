# Audit of the phase obstruction

[Proof](phases.md) · [Information lemma](information.md) · [Checker](check_phases.py) · [Target and sources](resilience-audit.md)

## Self-review on 14 December 2026

* The walk is on rows. Repetitions in a proposal with identical endpoints cause no problem because that proposal disappears during loop erasure. In particular the empty inner word gives a stay. Every proper nonempty prefix of a nondegenerate proposal has a free column name. For internal collisions, a closed subinterval fixes its initial label only when the entire draw returns, by conjugation.
* The conditioning estimates in the [shorter walk](mixing.md) apply to the full random draws. Conditioning only the row states and then treating the labels in a step as fresh uniform columns would be invalid. The largest exponent in the exclusion estimate is $`1/20+1/40+23/25=199/200`$ before division by $n$. In the supply of pairs, $`17/25-2/3=1/75>0`$ absorbs all the logarithms.
* In the [information argument](information.md), every state in the entropy telescope is a conditional mean at the **final** time. Earlier choices use only the current vector and current draw, so conditioning on the future unitaries and phases preserves the outcome probabilities. The forgotten-outcome formula is applied to projections, which is sufficient for the average squared energy. The vector selected at the end is independent of a fresh column difference. The scalar comparison uses the trace in the order $`\mathop{\mathrm{tr}} UR`$ with no adjoint on $U$.
* The near-eigenvector is flattened using independence of two coordinates of a random cell. The symbol function has mean zero before flattening, which is needed for the bias bound on columns. The exact obstruction exists, for example, in every nontrivial finite cyclic table using its first character. Odd cyclic tables have a transversal, so the implication has no general converse.

## Reproduction

Run `python3 -I -B -O check_phases.py` in this directory. This passed 58,016 half-step intervals with both word directions for outer lengths 0 through 6 and inner lengths 1 through 7. The check also verified the two unnormalised outcome sums and the phase-averaged covariance identity on 648 choices of three-dimensional inputs and permutations, including zero-probability outcomes. It clears the denominators before comparison and uses only Gaussian integers of small magnitude. In the notation of the checker the squared norm $r$ is at most 19, each measured entry has modulus below 7 and all intermediate scalar magnitudes are below $`10^7`$. These bounded tests support the algebra only. The proof uses no numerical search.

## Context

The [earlier literature screen](resilience-audit.md) and [spectral comparisons](mixing-audit.md) apply here too. [Montgomery, Section 11](https://arxiv.org/pdf/2310.19779#page=68) highlights the issue of finding structure behind the colouring. [Eberhard, Manners and Mrazović, Section 7](https://arxiv.org/pdf/2209.02180v2#page=19) use a walk on ordered pairs. We conclude a scalar relation with a quantitative error bound from failure of completion. Its proof uses neither an asymptotic count nor an assumed mixing bound. [Luria's block constructions](https://arxiv.org/abs/2609.08624v1) concern an upper bound on the minimum number of transversals. Further searches included approximate characters, abelian quotients, inverse theorems and Fourier and spectral criteria for quasigroups and Latin squares. This bounded screen found no resolution of the full conjecture and does not establish priority.

Written work of OpenAI Codex for Cinna Davis's project. No independent review, refereeing or Lean verification. The [odd-order conjecture](https://www.proofatlas.ai/open-problems/#problem-ryser-conjecture-on-transversals-in-odd-order-latin-squares) remains open.
