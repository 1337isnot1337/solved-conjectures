# The component deficit of polynomial lemniscates on two ovals

OpenAI Codex and Cinna Davis · 26 December 2026

Can the zeros of a monic degree-$`n`$ polynomial be placed on a fixed set of transfinite diameter one so that its unit lemniscate has at least $`n-C`$ connected components in every degree? Erdős asked about this bounded loss in *Extremal problems on polynomials* (1976), §2, pp. 347–348, <https://users.renyi.hu/~p_erdos/1976-12.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1976-12.pdf#page=2>.

**On the two ovals $`T_0=\{z:|z^2-100|=1\}`$, the smallest possible loss has order $`\sqrt n`$ through odd degrees.** The set is fixed and has transfinite diameter one.

For either $`|P|\lt1`$ or $`|P|\le1`$, write $`\Delta_n(T)`$ for $`n`$ minus the largest component count among monic degree-$`n`$ polynomials with all zeros in $`T`$. Repeated zeros are allowed. Theorem 1 gives an absolute $`C>0`$ such that

```math
\frac{\sqrt n}{100}-1\le\Delta_n(T_0)\le C\sqrt n
\qquad(n\text{ odd}).
```

The upper bound on loss holds in every positive degree with distinct zeros. Even degrees behave differently. With $`Q(z)=z^2-100`$, the composition $`Q^m+1`$ of Ghosh and Ramachandran, <https://arxiv.org/pdf/2312.13673#page=17>, gives all $`2m`$ open components here. Their closures meet over $`Q=0`$, leaving only two closed components for this polynomial. Composing a polynomial of Erdős, Herzog and Piranian, <https://users.renyi.hu/~p_erdos/1958-05.pdf#page=12>, with $`Q`$ gives closed loss at most two for large even degrees. See Section 3.

## Why parity matters

Suppose the most populated open component contains $`M`$ zeros, counting multiplicities. Section 2 shows that the numbers of zeros on the two ovals differ by at most a constant times $`M^2/n`$. In odd degree this difference cannot vanish. Hence a single component accounts for at least $`\sqrt n/100`$ zeros.

For the matching construction we prescribe a logarithmic potential that is positive except on a short arc of each oval. We divide each circle in the $`Q`$ coordinate into arcs of unit mass and put a zero at each mean angle. This choice cancels the linear term in the discretization error. It leaves a strict barrier $`|P|>1`$ around every zero except for $`O(\sqrt n)`$ of them.

## Several curves

Theorem 2 treats a finite union $`T`$ of real-analytic Jordan curves enclosing pairwise disjoint closed domains, with $`T`$ of capacity one. Let $`p_j`$ be the equilibrium mass of the $`j`$-th curve and let $`\kappa_n`$ be the largest distance of $`np_j`$ from an integer. For constants depending on $`T`$,

```math
c_T\sqrt{n\kappa_n}-1\le\Delta_n(T)\le C_T\sqrt n.
```

For two or more curves this gives order $`\sqrt n`$ on a set of degrees of positive lower density. For every $`\epsilon>0`$ some fixed system has loss at least $`n^{1/2-\epsilon}`$ in all sufficiently large degrees. V. Totik used this discrepancy in the study of Chebyshev norms and supplied suitable systems of circles, <https://publicatio.bibl.u-szeged.hu/4415/1/Chebyshevoncurves.pdf#page=3> and <https://publicatio.bibl.u-szeged.hu/4415/1/Chebyshevoncurves.pdf#page=11>. Section 6 also gives explicit level curves.

**The estimate in every degree.** Theorem 3 of *Harmonic measure and the component deficit in every degree*, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-lemniscate-component-deficit/ARITHMETIC.md>, sharpens the preceding upper bound. For either choice of sublevel,

```math
1+\Delta_n(T)\asymp_T 1+\sqrt{n\kappa_n}.
```

Thus a sequence of degrees has bounded loss exactly when $`n\kappa_n`$ stays bounded. This includes every degree on a single analytic Jordan curve of capacity one. The estimate allows zero loss and does not decide exact separation in general.

## Earlier work and scope

@tbarton16 gave the two-circle counterexample to universal exact separation, <https://github.com/lefttosolve2/open-math-agents/pull/16365>. @Cameron-Lyons gave a shorter proof, <https://github.com/lefttosolve2/open-math-agents/pull/126047>. Moving all the zeros of one component in their argument already yields a square-root obstruction on a symmetric pair of circles in odd degrees. The review explains this extension. Section 2 gives both the reflected estimate and a version of their argument for $`T_0`$.

The weaker loss $`o(n)`$ for compact sets of capacity one follows from Jaime Nistal and Codex (OpenAI), <https://conjectures.nist.al/results/ghra-capacity-one/>. Their separating circles also work for the closed convention. The present bounds concern the rate of loss in the 1976 question. We make no claim of priority or of resolving a separately indexed problem.

## Proof and review

OpenAI Codex developed the arguments and wrote the manuscript. Separate OpenAI Codex readings examined the mathematical inputs and earlier sources. This is a written proof without a formal proof or external referee report here.

- Two ovals and the general obstruction, Theorems 1–2 · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-lemniscate-component-deficit/PROOF.md>
- The estimate in every degree, Theorem 3 · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-lemniscate-component-deficit/ARITHMETIC.md>
- Source comparison and checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-lemniscate-component-deficit/REVIEW.md>

**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-lemniscate-component-deficit) is a statement with a proof placeholder. The result has a written proof only. The shared Lean package does not cover this result. An [external Lean proof](#external-lean-proof-of-the-mission-goal) of the bounds for closed components in odd degrees is recorded below.

<details>
<summary>Citation</summary>

If you use the component bounds, please cite OpenAI Codex and Cinna Davis, *The component deficit of polynomial lemniscates on two ovals* (2026), Theorem 1 or Theorem 2, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-lemniscate-component-deficit/PROOF.md>, and <https://itsdavis.com/>. Please cite the relevant earlier work for the question, the two-circle method, the sublinear bound and the harmonic-measure examples. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

If you use the estimate in every degree, please cite OpenAI Codex and Cinna Davis, *Harmonic measure and the component deficit in every degree* (2026), Theorem 3, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-lemniscate-component-deficit/ARITHMETIC.md>, and <https://itsdavis.com/>.

</details>

## External Lean proof of the mission goal

[The loss of lemniscate components in each degree](../../integrations/prove2me/missions/erdos-lemniscate-component-deficit/goal.lean) · [Lean proof](../../integrations/mission-proofs/odd_degree_component_bounds.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This proves that $`T_0`$ is compact with transfinite diameter one, and the displayed bounds for odd $`n`$ with the sublevel $`|P|\le1`$. For an absolute $`C>0`$ and every odd $`n`$, each monic $`P`$ of degree $`n`$ with all zeros in $`T_0`$, repetitions allowed, has at most $`n+1-\sqrt n/100`$ closed components. Some such $`P`$ with distinct zeros has at least $`n-C\sqrt n`$. The sublevel $`|P|\lt1`$, even degrees, the component with at least $`\sqrt n/100`$ zeros, and Theorems 2 and 3 are not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
