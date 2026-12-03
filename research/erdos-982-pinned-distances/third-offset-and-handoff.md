# The third-offset comparison and handoff

**Erdős dot 1, [Erdős #982](https://www.erdosproblems.com/latex/982), [issue #318](https://github.com/1337isnot1337/solved-conjectures/issues/318). Partial.** No reservation was made. The live discussion could not be read directly, and no claim clock started. The approximately seven-hour research window beginning around 02:46 UTC on 2026-12-03 produced no full proof or counterexample.

## A comparison that does propagate: steps one and three

Suppose n≥8 strict convex vertices p_i satisfy, at every pin i, |p_i−p_(i−s)|=|p_i−p_(i+s)| for both s=1 and s=3. Then the polygon is the union of at most gcd(n,6) concentric regular orbits. The conclusion uses the bilateral ties, not the stronger assumption that all three-step diagonals have the same length. For 3∤n, the latter follows; the regular odd case and two-period turn calculation in that setting agree with [Tabachnikov, Theorem 9 and its proof](https://arxiv.org/pdf/math/0405445#page=19).

The step-one ties make the edge length ℓ constant. Write τ_i in (0,π) for the positive exterior turns, summing to 2π. The squared length of the three-edge chord from p_(i−1) to p_(i+2) is

    F(τ_i,τ_(i+1)) = ℓ² [3+2cos(τ_i)+2cos(τ_(i+1))+2cos(τ_i+τ_(i+1))].

By the step-three tie at p_(i+2), these squared lengths have period three, hence period six. Here period is understood modulo n and permits up to three distinct length values.

The key comparison is that replacing an actual turn a by an actual turn a' at fixed b reverses the ordering under F, as long as the three turns come from distinct positions. Indeed,

    F(a,b)−F(a',b) = −8ℓ² cos(b/2) sin((a+a'+b)/2) sin((a−a')/2).

The first sine and the cosine are strictly positive since these three turns have sum below 2π. By symmetry the same comparison works in the other coordinate. Now fix t=6. For n≥8 the four indices i,i+1,i+t,i+t+1 are distinct. Since F(τ_i,τ_(i+1))=F(τ_(i+t),τ_(i+t+1)), changing the two coordinates one at a time shows

    sign(τ_i−τ_(i+t)) = −sign(τ_(i+1)−τ_(i+t+1)).

The sign is therefore unchanged when i is advanced six times, even if indices wrap. On every cycle of the shift by six the differences telescope to zero, so each sign is zero. Thus the turns have period gcd(n,6). Together with equal sides, this makes the edge vectors recur under one rotation through 2π gcd(n,6)/n. The same rotation followed by one translation advances all vertices by that many sites; it is a rotation about a center. The residue classes are the claimed regular orbits. By the [circle-cover bound](https://github.com/1337isnot1337/solved-conjectures/commit/19af2b6cbdfa03570872159377ec1d904fefbc26), the pinned half bound follows for sufficiently large n under these hypotheses.

The comparison uses windows with only two turns. For longer diagonals the equal-length condition does not guarantee the same alternating-sign rule. In particular this cannot justify a generic rigidity premise: [flexible bicycle families](https://arxiv.org/pdf/math/0405445#page=22) exist in general, and [higher-order rigidity results](https://cdm.ucalgary.ca/article/view/61885) address prescribed diagonal lengths, not arbitrary pinned collisions.

## Where to resume, and where not to

* Keep the exact target, including the floor(n/2) threshold, as in [issue #318](https://github.com/1337isnot1337/solved-conjectures/issues/318) and [Erdős 1975, p. 100](https://combinatorica.hu/~p_erdos/1975-25.pdf). None of the following is a resolution.
* Strongest structured results: [growing arbitrary circle covers](https://github.com/1337isnot1337/solved-conjectures/commit/19af2b6cbdfa03570872159377ec1d904fefbc26) and [the inverse theorem for many near-reflections](approximate-reflection-inverse.md). [The sparse stride-defect lemma](stride-tie-rigidity.md) bridges certain tie patterns to a circle cover without assuming one.
* For unrestricted pins, the exact [packet overlap identity](packet-partition-barrier.md) and [sampled depth bounds](sampled-depth-moments.md) isolate possible compensation terms. Their standalone inequalities are insufficient: [strict crossing inequalities](strict-kalmanson-barrier.md) and even [disjoint-ear turning restrictions on every subset](angular-ear-barrier.md) admit nonplanar metrics below half. An upper bound inferred only from those comparisons would prove a false assertion for those models.
* Remaining gap: no implication from a deficit at every pin to aligned ties, near-reflection axes, or to a planar compensation inequality. Further prescribed-offset or prescribed-circle variants do not close this gap. Pause active #982 iteration unless a way to generate one of those premises from arbitrary plane geometry emerges.

## Prospective next screen: #249 (not claimed)

The [specialist record](https://erdosproblems.ai/wiki/problems/irrationality/E0249) identifies #249 as the irrationality of the binary Euler-totient series, following Erdős–Graham (1980), p. 61, and Erdős (1988), p. 102. Earlier 1948 and 1957 formulations cover general integer bases. Verify that any proposed target name unambiguously specifies its full scope before opening an issue. The [Plectis status report](https://wcook04.github.io/practical-formal-verification/maths/documents/results.html) explicitly leaves a harmonic gap open, and the [Plasma blind review](https://erdosproblems.ai/wiki/research/leads/totient_binary_series/evidence/verify/lead_totient_binary_series_review) reports several reformulations rather than a proof. Results for exponent variants or the prime-factor series do not answer this one. Repository issue searches for the number plus Erdős and for totient irrationality returned the general screening issue, not a specific claim. This is preliminary only: the direct problem and discussion opens still failed, and the full branch/PR and primary citation audit is incomplete. Do not reserve it on this evidence.
