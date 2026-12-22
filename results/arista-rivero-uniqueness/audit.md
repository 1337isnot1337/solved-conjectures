# Arista–Rivero source comparison and self-check

[Proof](proof.md) · [Issue 1894](https://github.com/1337isnot1337/solved-conjectures/issues/1894) · 12 December 2026

## What is new

Jonas Arista and Víctor Rivero, *Implicit renewal theory for exponential
functionals of Lévy processes*, [2015 preprint, p. 8](https://arxiv.org/pdf/1510.01809v1#page=8),
state the conjecture just after Theorem 3. It asks exactly whether two
probability densities solving their (3) agree almost everywhere.
Theorem 3 proves uniqueness with an additional complete-monotonicity
and normalization property after scaling by a residual random variable.

In [v2 of 22 June 2023](https://arxiv.org/pdf/1510.01809v2#page=3)
and the [published introduction](https://www.sciencedirect.com/science/article/pii/S0304414923001254),
they retain the unrestricted question, omitting the earlier partial
argument. [Theorem 2.1, equation (2.1)](https://arxiv.org/pdf/1510.01809v2#page=7)
is the density identity in [our proof](proof.md), with the sign and
the unweighted $`k(te^{-y})`$ unchanged. The existence argument belongs
to the authors. The claim here is uniqueness from this equation alone,
its extension to probability measures and the residual estimate.

A key ingredient is classical. The cancellation in (5) is the
Feynman–Kac resolvent identity, in the order used by Fitzsimmons and
Pitman, [equation (38)](https://www.stat.berkeley.edu/~pitman/kac.pdf#page=11).
We include a direct derivation at zero discount with unbounded rate
because the unkilled potential may have infinite mass. The new step
for this question is to apply that cancellation to a Laplace test of
the density equation. Multiplying by $z$ in the test and keeping the
Jacobian $e^y$ in (2) are both essential to obtaining exactly the
state-dependent rate $`ze^{X_s}`$.

[Rivero's tail conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/195)
is (2.5) in v2. It concerns the high end of the distribution relative
to the maximum. Neither answer uses the other. The two questions
have different statements, original sources and proofs.

## Density and scope

For the original setting, existence of a density when $q=0$ and $X$
is nondeterministic follows, for example, from Behme, Lindner, Reker
and Rivero, [Theorem 5.8(v)](https://arxiv.org/pdf/1912.03052#page=13),
with integrator $`\eta_t=t`$ and driver $-X$. For $q>0$, condition on
the unkilled path. The map sending the exponential killing time to
the integral is strictly increasing and locally bi-Lipschitz on
finite time intervals, because the path is bounded on compacts.
This yields absolute continuity. For $`X_t=-ct`$ with $c>0$ and no
killing, the law is the point mass at $1/c$. The measure version
applies and there is no probability density solution in that case.

No moment assumption is implicit in (3). For example, take a unit
rate compound Poisson process with jump probabilities proportional to
$`n^{-3}`$ for positive integers $n$, killed independently at rate one.
Restrict to survival until time two, one jump in the first unit of
time and none in the second. On this event with jump size $n$ the
integral is at least $e^n$. Thus it has no positive finite power
moment, although the proof still identifies the law.

## Prior-resolution screen

This was a bounded search through 12 December. It does not certify
priority. I checked the [journal record](https://doi.org/10.1016/j.spa.2023.06.004),
both preprint versions, [Arista's publications](https://jonasarista.wordpress.com/research-publications/),
[Rivero's publications](https://sites.google.com/view/victor-rivero/research)
and the [Minchev–Savov survey, Section 3.2.7](https://arxiv.org/pdf/2510.19114v2#page=31).
Uniqueness for a Mellin recurrence with extra hypotheses, equations for
subordinators, the general resolvent formula and a proof that the true
density satisfies (1) do not by themselves identify all probability
solutions of (1).

Search terms included the authors together and separately, the DOI
and arXiv number, v1 (3) and v2 (2.1), renewal and potential measures,
density identification, implicit renewal, uniqueness, exponential
functionals, Laplace transforms and Feynman–Kac, including Spanish
variants. Searches covered arXiv, DataCite (including Zenodo,
ResearchGate, Valency Hub and figshare coverage), Hexagon, Palomar,
indexed social posts and subsequent papers. Semantic Scholar gave six
citing titles with four abstracts. OpenAlex's citation endpoint
returned HTTP 429. No full resolution surfaced.

I checked both repository branches and issue and PR records, the
Omega tracker and problem files, Principia Math, Marshall's results
and releases, formal-conjectures, open-math-agents, Atlas, Mathlib,
Justin Sun Prize records, OpenAI's manuscript index, the available
catalogues for mathdiscoveries, count-ex-machina, open-problems-catalog,
the graph-theory-AI projects, erdosproblemaday, aixiv and the Wikipedia
solved-problem list. This includes metadata and path searches of
snapshots, with the coverage limits that entails. There is no identified
Erdős, OEIS or Kourovka number. The closest repository hit, the tail
problem above, uses this paper for its regular-variation theorem.

## Verification

The Cinna Davis / Codex research campaign self-checked the argument.
In (4) one conditions at deterministic times, with the independent
lifetime observed only up to the conditioning time. The right side
of (5) is bounded by (3), while the left side uses an integrating
factor of total mass at most one. This justifies cancellation even
for the infinite-mean example above. Taking the Laplace argument to
zero tests possible infinite lifetime integrals. All statements are
analytic. No finite computation is used as a proof and there is no
independent review or external refereeing. The theorem has since been
[proved in Lean](FORMALIZATION.md).
