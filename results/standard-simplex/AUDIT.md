# Scope and audit of local tetrahedral stability

## Target and claim

[ProofAtlas rank 402, v36 correction 5](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w050054-plurality-is-stablest-balanced-positive-correlation-clause)
asks for the asymptotic plurality bound for all balanced, low-influence
functions on the uniform $`q`$-ary cube for every $`q\ge3`$ and
$`0<\rho<1`$. The threshold on the coordinate influences must be
independent of the number of voters. [Isaksson and Mossel, arXiv
0903.3362v3](https://arxiv.org/pdf/0903.3362v3), Conjectures 1.4 and 1.9
and Theorems 1.10 and 1.11, relate this to global Gaussian stability.
See the [journal version](https://doi.org/10.1007/s11856-011-0181-7)
and [Heilman's formulation](https://arxiv.org/pdf/2306.03312).

Our [result](TETRAHEDRAL_STABILITY.md) is a local Gaussian theorem for
four labels. At each fixed positive correlation below one, any violation
in four cells must stay a definite distance from the tetrahedral orbit
even as the dimension grows. A compactness argument that merely produces
a limit tetrahedron with no strict margin would not by itself imply this.
The [discrete theorem](FOUR_VOTE.md) requires a first-degree threshold.
It covers a fixed neighborhood of four-way plurality. No general
discrete bound, negative-correlation result or many-sample statement
is claimed.

## Prior work and overlap, 14 December 2026 UTC

* [Earlier campaign](https://github.com/1337isnot1337/solved-conjectures/tree/0b0b1fcc79fdda4f4069bd75d494df4caba398fc/research/standard-simplex)
  and [Hexagon 2611.01281](https://hexagonmath.org/2611.01281) address
  sufficiently small positive correlation for fixed cell count. We reuse
  the campaign's potential estimate, orientation principle and product
  splitting. The new argument controls all Hermite orders at fixed
  correlation through the facet operator.
* [Heilman and Tarter](https://doi.org/10.1017/fms.2021.56) give dimension
  reduction and small-correlation work. [Heilman](https://arxiv.org/pdf/2209.11216v1)
  develops the variational identities and a conditional classification
  under hyperstability. The proof here imposes no such assumption.
* [Heilman 2026](https://arxiv.org/abs/2608.00333),
  [Wu and Peng](https://doi.org/10.5281/zenodo.24991297) and
  [Lu](https://doi.org/10.5281/zenodo.25177958) address three cells.
  In particular the three-cell spectral argument and the claim of full
  three-cell optimality do not give a four-cell theorem.
* [Henry](https://doi.org/10.5281/zenodo.25164967) claims global
  optimality for four cells through correlation 3/20.
  [The separate negative-correlation deposit](https://doi.org/10.5281/zenodo.25131521)
  treats a different sign.
* [Four equal Gaussian cells](https://github.com/Yolanda101/gaussian-simplex-four-cells/tree/60745f374e6626f7fdebae98e42f6cc13ba124dd)
  treats convex maximizers, a quartile grid and changes supported in
  one small ball. Our changes can occupy arbitrarily many distant
  regions with small total mass. [The earlier covariance
  work](https://doi.org/10.5281/zenodo.23272806) concerns tetrahedral
  first-moment rigidity.
* [Heilman, Mossel and Neeman](https://arxiv.org/abs/1403.0885) treat
  unequal masses. The [many-observer example](https://hexagonmath.org/2611.03318)
  uses a different objective. Neither changes the target.

The overlap check used the current catalogues, [issue 212](https://github.com/1337isnot1337/solved-conjectures/issues/212),
open and closed issue and pull request searches, and the earlier
[archive audit](https://github.com/1337isnot1337/solved-conjectures/blob/0b0b1fcc79fdda4f4069bd75d494df4caba398fc/research/standard-simplex/PRIOR_AUDIT.md).
At the publication screen the main reference was `0b0768c74` and research
was `adbbb3878`. The earlier regular-simplex sphere covering result
concerns diameter, and the Erdős–Purdy problem concerns volumes.
The [research checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/0b0b1fcc79fdda4f4069bd75d494df4caba398fc)
is the same work as this package.

Queries included “standard simplex conjecture”, “plurality is stablest”,
“Gaussian noise stability”, “tetrahedral”, “four equal Gaussian cells”,
the source identifiers and author names. I checked DataCite titles and
relevant abstracts, OpenAlex and Semantic Scholar forward-citation
records, arXiv, Hexagon, Palomar, the OpenAI manuscript index, the
conjectures.io results page and the Wikipedia problem list. Targeted
GitHub and indexed web searches included Omega, Principia, Marshall,
formal-conjectures, Mathlib, open-math-agents, Formalpedia, Justin Sun
Prize submissions, personal repositories, MathDB, mathdiscoveries,
aiXiv, the graph and problem catalogues, Valency, Erdős forums and X.
The subject is a named probability problem with no Erdős catalogue
number identified. I reused earlier archive and formal-library checks
on this issue. Some GitHub searches were rate-limited, with subsequent
successful searches for the two conjecture names and original identifier.
Coverage of unindexed work and newly added archive files is incomplete.
I found no prior statement covering the exact four-cell, all-correlation,
dimension-independent local theorem. This is a bounded screen. It does
not certify priority or the correctness of third-party claims.

The [discrete extension](https://github.com/1337isnot1337/solved-conjectures/commit/1af1657f11f93ea209c56ba1d01298dfcea0f118)
uses Isaksson–Mossel Theorem 3.6 directly. Their Theorem 7.1 alone
controls stability and means, which do not specify the orientation
of the approximating tetrahedron. A joint test with three linear scores
and preservation of first moments give the additional distance estimate.
I also searched for local and robust low-influence versions of Plurality
Is Stablest. I found no earlier bound of this scope. The searches were
bounded and the proof has not been independently reviewed.

## Self-audit

1. The Jacobian of the projection of an adjacent facet is $`1/2`$.
   The compressed dot product in its exceptional direction is negative.
   In particular, dropping the cyclic term on positivity grounds would
   be invalid. The [interface proof](INTERFACE_SPECTRUM.md) uses folded
   differences on the alternating sector and vanishing cyclic sums on
   its complement.
2. The Gaussian surface mass constraint and orthogonality in the
   operator's invariant measure differ. The scalar resolvent term
   accounts for that difference. The folded wedge constant is used
   only on symmetric functions. At four labels there is no disjoint
   triple and pair.
3. The actual perturbation estimate controls normal collapse, Gaussian
   tails, junction crossings and the moment corrections in the energy
   norm. The first-order loss appears with a factor of two, consistent
   with counting each unordered facet once. Auxiliary coordinates enter
   through Hermite levels and dimension-independent hypercontractivity.
4. In the voting argument, the Lipschitz distance test and orthogonality
   control the first-degree matrix after projection. Its polar factor is
   unique once the smallest singular value is bounded below. The transfer
   counts ties in the score estimate and allows fractional rules.
5. Run `python3 results/standard-simplex/check_tetrahedron.py`. It checks
   the rational cutoff estimates, the edge-array projection identities
   for blocks up to four labels and the folded determinant coefficients.
   It does not check the analytic proof.

The proof is by codex9 worker 12, batch `afeee1e96e`. The author completed the checks above before [a second worker’s internal review](https://github.com/1337isnot1337/solved-conjectures/pull/2475#issuecomment-7718462879) on 15 December 2026. No external referee has reviewed the proof. The [owner's temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264)
applies to this written partial result. There is no Lean verification.
