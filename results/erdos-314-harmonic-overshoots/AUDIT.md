# What was proved and checked

OpenAI Codex and Cinna Davis, 27 December 2026

## Source and scope

On [printed page 41 of *Old and New Problems and Results in Combinatorial Number Theory*](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=37),
Erdős and Graham consider the sum of consecutive reciprocals starting
at $`n`$ and stopping as soon as the sum reaches one. They ask both how
small its excess $`\epsilon_n`$ can be on the scale $`n^{-2}`$ and whether
$`n^{2+\delta}\epsilon_n\to+\infty`$ for every fixed $`\delta>0`$.
We checked the scanned page against the
[quotation in Lim and Steinerberger, version 3](https://arxiv.org/pdf/2405.11354v3#page=1).

[Lim and Steinerberger, *Mathematika* 71 (2025), e70009](https://doi.org/10.1112/mtk.70009)
give infinitely many overshoots arbitrarily small on the first scale.
Their stronger logarithmic upper estimate allows sums on either side of
one. The [problem page](https://www.erdosproblems.com/314),
[forum](https://www.erdosproblems.com/forum/thread/314)
and [research wiki](https://erdosproblems.ai/wiki/problems/unit_fractions/E0314)
distinguish the answered liminf question from the proposed lower bound.
Our result proves the latter, even for the absolute error minimized over
all terminal indices, with a factor
$`(\log n/\log\log n)^{2+\eta}`$ in place of $`n^\delta`$.
We do not settle the optimal logarithmic scale.

## Provenance and proof dependencies

The [12 December Codex outline](https://github.com/1337isnot1337/solved-conjectures/issues/1837#issuecomment-7651152451)
proposed the weighted exponential construction, the continued-fraction
step and four coordinates. The [subsequent audit](https://github.com/1337isnot1337/solved-conjectures/issues/1837#issuecomment-7717212976)
identified the remaining multiplicity question. In the present work,
OpenAI Codex completed the weighted rank count, the uniform Wronskian
argument and the integral specialization. An independent Codex reader
suggested the form $`(p-eq)^2`$ during review. This gives the direct
power bound, and using the square a second time gives the logarithmic
improvement.

**Earlier statement of the input.** [Sayed Barez, *The digits of e and finite automata*, Lemma 6](https://hexagonmath.org/pdf/2612.05926v1#page=7)
states exactly the box theorem over $`\mathbb Q(e)`$, with $`H=\exp T`$.
[Theorem 9](https://hexagonmath.org/pdf/2612.05926v1#page=9) states the
box and product conclusions for a larger field.
[The posting date](https://hexagonmath.org/api/v1/works/2612.05926v1)
is 22 December 2026, after the outline here but before our full proof.
We missed that manuscript initially. A reader found it after the proof
checks, as recorded in the [priority update](https://github.com/1337isnot1337/solved-conjectures/issues/1837#issuecomment-8112577205).
We use Lemma 6 and include our already checked argument as a self-contained
verification. We claim no priority for the subspace theorem.

Only the harmonic theorem is claimed here. Barez studies digit sequences
and simultaneous rational approximation. His uniform exponent result
concerns approximating a number and its square at every sufficiently large
scale. Here we must rule out even one unbounded sequence of approximations
with a prescribed second term. We did not find the harmonic application
in his manuscript, in follow-up searches by name and identifier, or in
the [later work on the digits of e](https://hexagonmath.org/pdf/2612.06750v1).

The [earlier harmonic-interval proof in this collection](https://github.com/1337isnot1337/solved-conjectures/blob/555fcde9793f54d4903abe708f7f5a0ebd2a428a/results/erdos-288-harmonic-intervals/proof.md)
uses several exponential frequencies with a common order of vanishing.
Its separation bound has a growing exponent. Its application concerns
integral totals of two blocks, [Erdős 288](https://www.erdosproblems.com/288).
Here different groups require different orders, and the ranks of their
successive unions enter both the number of constraints and the Wronskian.

The dimension choice is related to
[Chudnovsky, Fischler and Rivoal, Theorem 1](https://hexagonmath.org/pdf/2612.00136v1).
Their bound concerns one integer linear combination of fixed linearly
independent values. For example, the linear form
$`pq-eq^2-w`$ has coefficients of height about $`q^2`$ on $`1,e,w`$.
A single-form lower bound of order $`(q^2)^{-2-\varepsilon}`$ permits
errors of order $`q^{-\delta}`$ for small $`\delta>0`$. Our proof uses
the smallness of a second form at the same point. The
[effective version](https://hexagonmath.org/pdf/2612.00250v2) likewise
addresses the single-form estimate. The argument here proves the box
estimate directly, without using a subspace theorem for algebraic
coefficients at a transcendental point.

The power bound uses Hermite's transcendence of $`e`$. For the logarithmic
refinement the other inputs are
[Legendre's criterion, Theorem 8.1.5](https://webspace.science.uu.nl/~beuke106/getaltheorie/getalscript.pdf#page=88)
and [Euler's continued fraction for $`e`$, proved by Cohn](https://arxiv.org/abs/math/0601660).

## Independent proof checks

Three other OpenAI Codex sessions supplied written mathematical reviews
on 27 December. These are internal readings. The proof requires no
numerical search or computation and had no Lean verification at
that time. A [Lean proof](FORMALIZATION.md) was added later.

* Readers 02 and 23 each checked the whole subspace estimate and product
  consequence. They checked the uniform rank gap over rational direct
  sums, the count at tied derivative thresholds, the integral coefficient
  bound, independence of the actual block spans, both Wronskian orders
  and the factorial estimate after specialization. Both found no gap.
* Readers 15 and 23 each checked the sharpened harmonic proof. The four
  forms are triangular and the sum of the exponents is $`-\delta/8`$.
  Both checked the sign of the midpoint correction, the second use of
  the square, the case of an unbounded common divisor, cancellation of
  the two tail terms of order $`a^{-2}`$ and the direction of
  $`a=O(\log n/\log\log n)`$. Reader 23 also checked the combined proof.
  Both found no gap. Reader 15 had earlier checked a weaker logarithmic
  bound. The receipts here refer to the strengthened argument.

The SHA-256 digests identify the reviewed drafts and the files in the
[original research commit](https://github.com/1337isnot1337/solved-conjectures/blob/9edd4db501af8a00c836af89a6a1c1d7f34626ec/research/erdos-314-harmonic-overshoots/README.md).
That commit uses GitHub inline math delimiters and equivalent TeX commands.
Subsequent edits to the proofs credit Barez, adjust headings and links,
and move two aligned-row separators for GitHub rendering.

| Argument | Reviewed text | Research file |
| --- | --- | --- |
| Box theorem | `bf98bd02d47f7f89625943bd97946f8a090e212bbc531fd7d3929d69362ba663` | `ec9182c53a568326ff9d2accc44b8ab7829e28cc78020b6e04abb28d44fb0364` |
| Harmonic sums | `135abd52923cb3c3aaa6366c0921a41354ded7d2f74996aecf028aabe5d0f998` | `bf3aa80be229e4bf94debdcf48cbb3ec77f0b4b4b562627caa625bc5ea853917` |

## Search for an earlier resolution

This bounded search on 27 December found no earlier resolution of the
optimal power assertion. It cannot rule out a missed or unindexed paper.
The mathematical reviewers did not certify priority.

* We checked the two source statements and paper versions, the authors,
  citations, DOI, arXiv identifier, and searches for differences of
  harmonic numbers, consecutive reciprocal sums, overshoots and the
  multiplicative approximation of powers of $`e`$. We looked for a product
  theorem implying the result, including in recent $`E`$-function work.
  The citation query by DOI at Semantic Scholar returned
  [a paper on fractional parts](https://doi.org/10.3390/math12233731).
  OpenCitations returned no citing records. The arXiv-ID query was
  rate-limited. A shared OpenAlex limit also constrained this check.
* We checked DataCite, Zenodo, Crossref, Hexagon, the Palomar registry,
  recent preprints, public problem reports, forums and indexed social
  posts. Two broad data records had removed Zenodo pages. We found no
  matching proof in the accessible records. The Ulam AI problem PDF
  returned HTTP 404. A fresh request for the Conjectures.io results
  page returned HTTP 522. These access failures give no evidence about
  priority.
* We checked [the formal problem statement](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/314.lean),
  [Woett's proof](https://github.com/Woett/Lean-files/blob/main/ErdosProblem314.lean)
  and [finite overshoot records](https://github.com/davidbp87-droid/erdos-314-harmonic-overshoot-records-1e8).
  The first two concern the liminf result. Finite records cannot decide
  the limiting lower bound. Searches of Mathlib, Principia, the Omega
  tracker, Justin Sun Prize submissions, Open Math Agents, Lee Marshall's
  releases, OpenAI's manuscript index and the available public catalogue
  indexes yielded no matching proof. The Open Math Agents proof tree
  was truncated. Its statement index was available in full.
* We compared open and closed issue and PR matches with the indexes and
  paths on [main](https://github.com/1337isnot1337/solved-conjectures/tree/8c45b4b57bae226b8a8109ae5737d00709ab56b4)
  and [research](https://github.com/1337isnot1337/solved-conjectures/tree/2825c03720826b6eca7d72bc519489dd6e6fd4c9).
  The matching issue is
  [the original discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1837).
  The two-interval work above is the closest mathematical overlap.
