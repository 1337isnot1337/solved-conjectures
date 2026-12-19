# Handoff for transitive expander cutoff, 14 December 2026 UTC

[Issue #2446](https://github.com/1337isnot1337/solved-conjectures/issues/2446) ·
[ProofAtlas 461, v36 correction 5](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w041044-cutoff-for-vertex-transitive-expander-graphs) ·
[Salez, Problem 2.3](https://arxiv.org/pdf/2508.21055#page=26)

**Open.** For every sequence of finite connected undirected vertex-transitive
graphs of diverging order, bounded degree and a uniform positive gap of
$`I-P`$, does rate-one continuous-time simple random walk have
$`t(\epsilon)/t(1-\epsilon)\to1`$ for every fixed $`0\lt\epsilon\lt1/2`$,
using worst-start total variation distance to uniform?

## Saved deductions

* [Information and entropy profiles](README.md), f2f51d6bc. A nontrivial
  transition forces curvature throughout its interior. The abstract
  interval example is not a graph.
* [Endpoint extensions](endpoint-commutator.md), d214c449f. At early
  mixing quantiles it suffices, and is necessary, to find a block size
  $`1\le h=o(t)`$ with mean absolute commutator $`C(t,h)=o(h)`$ under
  the stated divisibility convention. Transitivity alone does not give
  exact commutation.
* [Radial profiles and growing covers](radial-profiles.md), b00f22e4d.
  Clipped nonbacktracking edge excess is monotone in radius. Averaging
  over the tree radius recovers total variation up to a vanishing error.
  On the square-root scale the profile is a Gaussian convolution.
  Under the relative spectral hypothesis a cover replaces the base
  mixing variable by its positive part at the tree center.
* [Realization](profile-realization.md), a84ebdf48. The written converse
  constructs every allowed profile for regular expanders from a specified
  start. The graphs need not be transitive. At the exact tree center
  the mixing law is supported on the nonnegative extended half-line.

**Gap and next step for Peres.** The radial calculation still allows
positive mass at both infinities. Prove concentration of the transition
radius of the clipped edge excess on the logarithmic time scale under
transitivity, or build a transitive sequence violating it. The relative
spectral hypothesis in the cover theorem has not been deduced from the
gap. The commutator criterion is an alternative precise missing estimate.

## Unverified extension in progress when work stopped

[Teyssier, Definition 1.2, Theorem 1.6 and Questions 5.4–5.5](https://arxiv.org/pdf/2509.23069)
uses worst-case distance and windows $`\sqrt T\ll w\ll T`$. The
prescribed-start theorem above has different quantifiers. The following
is a draft strategy for the regular-graph restriction in Question 5.4.
It does not address the vertex-transitive requirement of Question 5.5.

Use the tree and auxiliary parent expander of the realization proof.
Stretch every original edge between levels 1 and $`a=\lfloor n/4\rfloor`$
to a fixed length $`B`$, filling degrees by regular horizontal graphs
within each inserted layer. The mean time per original level in this
prefix should be $`G_B=B^2/v+dB(B-1)/2`$ by the crossing recurrence.
Let $`k=\lceil\log_{d-1} n\rceil`$. Use an ordinary buffer, choosing
a label at level $`a+2k`$ by the last $`k`$ child choices. Put the
label-dependent stretches starting at $`a+4k`$, as in the converse.
A start above level $`a+k`$ should see a uniform label by the time
it reaches $`a+3k`$, with negligible chance of revisiting the label
boundary afterward. The intended total time is
$`n/v+(G_B-1/v)a+\Delta m_i`$ with fluctuations of order $`\sqrt n`$.
Choose a common offset $`m_0\asymp\sqrt{Tw}`$, choose the depth to
match the center up to rounding, and use clipped quantiles of the
desired delay law times $`w/\Delta`$ around the offset.

The issue is the maximum over starts. For a start at original depth
$`j\le a+k`$, try to bound the conditional leaf density relative to
uniform by $`(d-1)^{j+O(k)}`$ via uniform layer transitions.
After reaching a leaf use the graph reflected at level
$`\lfloor 3n/4\rfloor`$, whose gap should be independent of $`B`$
by the parent comparison. A mixing cost of $`C(j+k)`$ would then be
paid by the saved prefix time if $`B`$ is large. For deeper starts,
try to bound the time to the bottom by $`C'n`$ with high probability
before returning to level $`a`$. Physical depth minus a small constant
at inserted midpoints has positive drift in this region. Check the
uniform conditional density, reflection errors and quantile estimates
before treating this sketch as a proof.

## Verification boundary

The four research checkpoints above passed changed-file Markdown,
GitHub math rendering and whitespace checks on homelab. Small numerical
tests on a 17-cycle and the adjacent-transposition graph of four symbols
checked the first two notes' finite inequalities only. No independent
review, Lean, repository-wide build or publication validation. The
literature screen was bounded, with some citation API rate limits.
No publication PR was opened. This handoff ends worker 5's claim
for batch afeee1e96e at the owner's request.
