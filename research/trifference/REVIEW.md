# Review of the weighted estimate for trifferent codes

**15 December 2026.** This independent internal AI review covers the
[written argument at b8fec5094](https://github.com/1337isnot1337/solved-conjectures/blob/b8fec50941f3e66f6c3d8d03744172108c2dbc31/research/trifference/README.md),
by OpenAI Codex, worker 1 of batch `afeee1e96e`, for Cinna Davis's project.
I found no remaining gap in the inequalities. The exact rate asked for in
[issue 2445](https://github.com/1337isnot1337/solved-conjectures/issues/2445)
remains open. The review covers no external refereeing or Lean verification.

## What improves

[Guruswami and Riazanov](https://arxiv.org/abs/1805.04151) describe the
perfect hashing problem. For three letters,
[Girardi, Della Fiore, Lami and Dalai, Lemma 2](https://arxiv.org/pdf/2612.20309v1#page=5)
bound the magnitude of the signed ordered triple sum by
$10\lambda^n$ for real coefficients of modulus at most one, where

```math
\lambda=\left[9(1+2^{-4/3})^3\right]^{1/4}=2.2254765\ldots .
```

For a code of size $M$, (4) gives $5M(9/2)^{n/4}$ even for complex
coefficients. Substitution of the elementary bound $M\le 2(3/2)^n$
gives $10\lambda_{\ast}^n$ with

```math
\lambda_{\ast}=\frac32(9/2)^{1/4}=2.1847129\ldots .
```

Keeping $M$ in the estimate lets the mean size after restriction cancel
the normalization. Thus (5) and (6) control the off-diagonal part of
[their polynomial (36)](https://arxiv.org/pdf/2612.20309v1#page=8)
without the size penalty present in
[their (49)](https://arxiv.org/pdf/2612.20309v1#page=10).
The two numbers above are bases for a **triple sum**. Neither is a bound
claimed here for the optimal growth factor of codes. The separate step
comparing with the diagonal to obtain a better rate is outside the result.

## Audit of the argument

1. **Projection and rank.** At a nonzero block of the fixed projected
   sum, every incident word uses one of the same two letters. At a zero
   block the edge's endpoints agree. A third incident word must therefore
   make a rainbow with that edge in a deleted position. The forbidden
   letters chosen for the edge exclude every such third word and retain
   both endpoints, even when the deleted strings repeat. The inequality
   matrix on three letters has binary rank two. Tensoring it and taking
   a spanning forest proves (2) for arbitrary projection fibers. With
   no deleted positions the tensor is the one-by-one matrix with entry
   one. The construction for the limitation uses at least one deleted
   coordinate, two shifts and pairwise incomparable equal-weight strings.
   It exhibits one large graph and says nothing about the average graph.
2. **Energy.** For each projected sum apply Cauchy–Schwarz over its
   incident vertices, with the neighbor sum attached to each coefficient.
   For fixed first endpoint, summing the squared neighbor sums over all
   projected sums costs at most $A+X$. This charges ordered collisions
   once. After weighting by $4^{|I|}2^k$, a forced deletion contributes
   $2(1-t)$ instead of $2+2t$. The resulting ratio is at most one half
   exactly on the stated interval within $[0,1]$. The row bound follows
   by keeping a specified word in a random binary box, which has room
   for at most one further word. Symmetrizing the coefficient products
   now bounds the collision term by the squared coefficient norm.
3. **Complex weights.** Parseval is applied to the square of the Fourier
   sum. Its zero-sum diagonal is the sum of squares of the coefficients,
   whose modulus is at most $A$. The off-diagonal norm costs at most
   $2(2+2t)^{n/2}A$. The diagonal costs at most $(1+3t)^{n/2}A$.
   Since $1+3t\le 2+2t$, the squared total gives the factor nine.
   The unweighted endpoint alone also follows from the earlier Sidon
   argument. The useful gain comes from the distance weights.
4. **Signed triples.** The parity identity counts three disagreements
   at a rainbow and zero or two elsewhere. The two restored endpoints
   cost at most $2M$ in total. The sum over ordered distinct pairs
   counts each nonzero binary sum at most twice. Hölder at $t=1/2$
   gives the claimed bound since $36^{1/4}+2\lt 5$.
5. **Restriction and tilt.** With at least three survivors, equal free
   projections of two would prevent a rainbow with any third survivor.
   With fewer, the off-diagonal triple sum vanishes. The four possible
   local factors are $1$, $(1+p)/2$, $1/2$ and $-p/2$. For the tilt,
   a two-letter restricted coordinate uses the constant and sign basis.
   In a free coordinate the larger bounds for the three Fourier
   coefficients come from the equal-pair case since
   $E+E^{-1}\ge 2$ and $E^{-1}\le 1$. Factoring each term between the
   first word and the ordered pair is valid by injectivity on survivors.
   The conditional first moment still applies because the coefficient
   bounds are uniform in the forbidden letters. This also covers both
   endpoints of the restriction probability and zero tilt.

## Scope of the prior-work check

I compared the [Zenodo version](https://doi.org/10.5281/zenodo.25136973)
with [arXiv v1](https://arxiv.org/abs/2612.20309v1), including Lemma 2,
Lemma 3, (36) and (49). Their Theorem 2 already gives a strict growth
improvement over the elementary box bound.
[Mergen, Theorem 1(3–4) and Remark 1](https://doi.org/10.5281/zenodo.25173676)
give a closely related rank method and the model for the construction.
Mergen fixes the **exact** set of coordinates of disagreement. Here the
graph fixes a binary sum on retained positions and permits arbitrary
disagreements on the deleted ones. Applying the exact-support estimate
separately to every possible disagreement set would lose the common
rank control used before averaging. The construction and rank argument
owe this precursor explicit credit.
[Bhandari and Khetan](https://arxiv.org/abs/2611.33212),
[Yuan and Zhu](https://arxiv.org/abs/2611.11262) and
[Demin](https://doi.org/10.5281/zenodo.25119333) address other bounds,
including constructions.

I searched both repository branches and the issue and PR history, the
authors' material, arXiv, DataCite, OpenAlex and indexed public records for
trifference, trifferent codes, perfect three-hashing, signed triples,
weighted fourth moments, support rank and the source identifiers. I also
checked formal and AI project listings including the Omega tracker,
Principia Math, Lee Marshall's releases, Mathlib, Formal Conjectures,
Open Math Agents, Formalpedia, the Justin Sun Prize, Hexagon, Palomar,
Conjectures.io, OpenAI's index and related catalogue and forum searches.
I found no earlier occurrence of this weighted bound for arbitrary codes.
This search is bounded. Index coverage of the newest deposits is uneven,
OpenAlex lacked the GDLL arXiv record, and Semantic Scholar throttled
some citation requests. There is no claim of priority.

## Reproduction

From the directory containing the checks, run

```sh
python3 -I -B check.py
python3 -I -B check_transfer.py
```

The [moment check](check.py) replayed the 109 nonempty trifferent codes
of lengths one and two, the tetracode and its constant extension, each
with two weight systems. The [transfer check](check_transfer.py) computes
the defining squares with their diagonal removed and separately enumerates
all free or forbidden choices in every coordinate. It checks the normalized
survivor count and the signed identity using rational arithmetic for
$E=1$ and $E=3/2$. Both polynomials have degree at most $n$ in $p$, so
$n+1$ distinct evaluations suffice for each example and tilt. All 662
comparisons on 111 codes passed on homelab. The general proof does not
depend on the checks.
