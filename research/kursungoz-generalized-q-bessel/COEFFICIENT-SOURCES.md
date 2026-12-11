# Sources, scope and checks for eventual unimodality

[Proof](COEFFICIENTS.md) · [Earlier reduction](STRUCTURE.md) ·
[Tracking issue #166](https://github.com/1337isnot1337/solved-conjectures/issues/166)

## Exact target and scope

The primary source is Kağan Kurşungöz, [*An Alternative Generating
Function for k-Regular Partitions*, version 1, Theorem 3 and Conjecture 4,
pp. 8–9](https://arxiv.org/pdf/2502.17117v1#page=9).
The [author's seminar slides](https://pages.mtu.edu/~wjkeith/PartitionsSpecialtySeminar/Kagan-Kursungoz-Apr2025.pdf#page=21)
repeat the question. It concerns the coefficients **in the variable**
$`q`$ of the polynomial at each fixed parameter vector. Unimodality as
one varies a parameter of a classical Bessel number is a different
question, as the author observes on p. 9.

The new result treats every profile above one absolute weight threshold,
with no bound on the permitted cycle lengths or number of cycles.
The proof is nonquantitative. We do not know whether the finitely
many possible exceptions include any actual exceptions. This is a
partial result, without independent review or formal verification.

The [earlier research](../2026-11-21-combinatorics-kursungoz/notes.md)
and the [second note](STRUCTURE.md) already derive the reversal and
the flattened-cycle interpretation, involving the statistic in
[Ira Gessel's exponential formula](https://doi.org/10.1016/0012-365X(82)90189-3).
The proof uses their reduction. It requires control separately at each
cycle type. Summing over cycle types having a given number of cycles
does not give this control.

For context, the [central limit approach for tournamented major index](https://github.com/Caleshu/math-conjectures/blob/b456eb4c6b7936312a09bbf984d5b333b891315d/ResearchNotes/BressoudGoulden/CentralUnimodality.md)
also conditions on exponential clocks and uses Fourier bounds and
first-order projections. Reading those notes suggested looking for
central estimates here. This statistic has ordinary uniform factors,
with exactly one omitted length per cycle. The proof above develops
its estimates directly and uses a descent with external factors for
the tails, plus a two-face comparison when singletons predominate.

## Bounded literature and duplicate check, 11 December 2026

I checked the paper, author and arXiv number, the partition and Bessel
formulations, Gessel's formula, inversions of flattened permutations
of fixed cycle type, and variants with log-concavity, local limits and
eventual unimodality. I also checked [MathDB](https://mathdb.com/p/367260/unimodality-conjecture-for-the-coefficients-b-n-k-ldots-n-1)
and the [Emergent Mind listing](https://www.emergentmind.com/open-problems/unimodality-generalized-k-regular-partition-polynomials).
I found no solution to the full statement or earlier uniform eventual
theorem in that search.

The [venue checklist](../../docs/prior-art-venues.md) screen included
arXiv, DataCite records including Zenodo, figshare, ResearchGate and
Valency, Hexagon, Palomar, Omega, trureturing.org, Principia proof texts,
Lee Marshall's results, formal-conjectures, Mathlib, Justin Sun Prize
submissions, personal repositories and indexed social posts.
I also screened the OpenAI index, mathdiscoveries.org, open-math-agents,
graph-theory-AI, the open problems catalogue, count-ex-machina, aiXiv,
Erdős Problem a Day and Wikipedia's solved list. Some were path, title,
catalogue or release checks only. No corresponding numbered Erdős
problem or specific OEIS claim was used. Semantic Scholar returned no
forward citations to the arXiv paper and OpenAlex searches were rate
limited. Repository searches included both permanent branches, existing
issue and PR records and the two prior research notes. These searches
cannot rule out unindexed work.

## Mathematical checks

I checked the centered pair term in (4) against the two possible
deletion orders. The omitted totals change by one adjacent swap in
the variance calculation. The denominator in the high-frequency bound
is an average over uniform distinguishable orders, before tilting by
the number of words, which is why the product of box lengths cancels.
The square budget in Section 3 must survive a whole sequence of
singleton deletions. The descent keeps the boxes through those steps
and charges a fixed relative decrease for each discarded one.

For the large-singleton range I checked that fixing a coordinate at
its upper endpoint in the first difference uses the box **length**,
one beyond its largest allowed value. The grid estimates must cover
colliding slot indices and eliminate a separate coordinate. The small
excess argument treats the jump of the one-coordinate density at zero
explicitly. No numerical threshold is inferred from those arguments.

[The exact checker](check_coefficients.py) uses only Python's standard
library. From this directory run the following command.

```bash
python3 check_coefficients.py
```

It compared 46,233 permutations of sizes one through eight, grouped
into 66 cycle profiles, with 420 assignments of nonsingleton slots.
It checked the coefficients, the signed endpoint counts for the first
two differences when there are enough coordinates, and the conditional
mean shifts for 120 first-length choices. All checks passed. These
finite checks test formulas used in the proof. They do not certify
the analytic argument or exhaust the remaining parameter range.
