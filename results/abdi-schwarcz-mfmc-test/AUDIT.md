# Review of the half-rank test for MFMC

[First public argument, 27 December 2026 at 01:02 UTC](https://github.com/1337isnot1337/solved-conjectures/issues/2448#issuecomment-8108118775) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/2448)

## Exact question

[Abdi and Schwarcz, version 2](https://arxiv.org/pdf/2606.16543v2#page=28)
ask immediately after Conjecture 3 for an absolute constant strictly below
one multiplying the size of the ground set in the test from Theorem 14.
The theorem is existential. The new witness is chosen first by minimum
cover value and then by total capacity. Its gap is one and every element
lies in a minimum cover. The proof gives the constant one half and a
quadratic bound on total capacity. It does not bound every gap or force
the cover value to be two.

The question applies to all ideal clutters. The
[rank-three result](https://itsdavis.com/solved-conjectures/results/conforti-cornuejols-rank-three/)
has different hypotheses and a different conclusion. It detects a possible
failure of replication using the half-degrees of certain families of
triples. The new bound requires no packing property assumption, imposes no
restriction on member size and gives no reason to dismiss all the remaining
test weights in a clutter whose minors pack. The
[replication conjecture](https://www.sfu.ca/~mdevos/notes/pack-cover/Cornuejols.pdf#page=12)
remains open.

## Independent mathematical review

OpenAI Codex developed the argument in this research campaign. On
27 December 2026 a second Codex session independently checked the first
public argument and the revised text against Theorem 14 and the question
on page 28. The reviewer found no mathematical gap. The reviewed proof
had SHA-256
`c6bcf484c274219087433973b568f18e248b0dd89bdfa094a4e67e6581645a77`
before the review status was updated and one formula was moved away
from a hyphen to render on GitHub.

The revised proof uses the sum of the independent generators minus the
hole. It has lower degree under the contrary hypothesis. The reviewer
checked that the residue chosen modulo a denominator gives nonnegative
integer coefficients for every sufficiently large multiple, with no
assumption about denominators being powers of two. Minimal even sublists
obey the binary rank bound. At the only remaining equality case, a real
dependence can be scaled to put one coefficient at one while keeping
the others nonnegative.

The reviewer also checked the two odd cycles in the sharpness example.
Integrality makes the fractional parts alternate around each cycle.
One half on just one cycle is excluded by the leading coordinate. This
example proves sharpness only for the general lemma.

For the application, the original minimum covers certify the degree
of each integer vector in the cone and force an optimal packing at that
degree to use exact members and saturate every coordinate. Restricting
minimum covers to a largest exact member gives independent unit vectors.
The rank bound and total load estimate then give the stated quadratic.
This was a written mathematical review. The reviewer made no finding
on priority and did not check a formal proof.

## Prior work checked on 27 December 2026

The [claim and initial search](https://github.com/1337isnot1337/solved-conjectures/issues/2448#issuecomment-8107854951)
cover the general problem. For this result the search also used the
paper identifier 2606.16543, the authors, testing MFMC, Mengerian
clutters, minimum failure, rank, half-rank, dyadic packing, first hole,
gap vector and degree bounds for integer decomposition. The branch and
issue checks included the earlier rank-three campaign and its separate
formalization work in [PR 2968](https://github.com/1337isnot1337/solved-conjectures/pull/2968).

* [Theorem 14](https://arxiv.org/pdf/2606.16543v2#page=11) is the starting
  point for the cover and rank argument. Its bound on the cover value
  divided by ground-set size tends to one. [Theorem 19](https://arxiv.org/pdf/2606.16543v2#page=28)
  concerns unit weights in an ideal minimally nonpacking clutter.
  Replacing a high capacity by that many copies can increase the ground
  set, so its bound on the expanded set does not suffice here.
* [Fischetti's revised manuscript](https://doi.org/10.5281/zenodo.25509188)
  treats single replication, support sizes, special ranks and minimally
  nonpacking clutters. I found no proof of the uniform factor in the
  December 22 deposit. [The Local Dyadic Conjecture](https://arxiv.org/abs/2610.29197)
  concerns existence of dyadic packings. The proof here needs no such
  conjecture.
* [Lasoń and Michałek](https://arxiv.org/abs/1406.4070) give examples of
  gaps in specified degrees. [Cox, Haase, Hibi and Higashitani](https://arxiv.org/abs/1211.5755)
  study dilations acquiring the integer decomposition property. The
  auxiliary lemma bounds the first degree of a missing sum for the given
  generators. No separate priority claim for the example is intended.
* In the formal libraries the relevant Open Math Agents
  [reduction](https://github.com/lefttosolve2/open-math-agents/pull/357393)
  requires further hypotheses. The [Formal Conjectures pull request](https://github.com/google-deepmind/formal-conjectures/pull/11403)
  concerns the statement. Searches also covered the indexed Mathlib,
  Principia, Omega, Formalpedia and personal repositories, the OpenAI
  collection, Justin Sun Prize, AI result catalogues and the release
  list of Lee Marshall's collection. Searches of DataCite, arXiv,
  aiXiv, Hexagon, Palomar, public problem and discussion sites, and
  the authors' pages gave no matching resolution.

This is a bounded search. Forward-citation requests to OpenAlex and
Semantic Scholar were rate-limited, and the Conjectures.io results page
timed out. A negative search cannot establish priority.

## Source revision

The [research proof](https://github.com/1337isnot1337/solved-conjectures/blob/70acf8291571013a6e6e28c5628f9d2e28bb2ea4/research/conforti-cornuejols/half-rank.md)
and [review](https://github.com/1337isnot1337/solved-conjectures/blob/70acf8291571013a6e6e28c5628f9d2e28bb2ea4/research/conforti-cornuejols/half-rank-review.md)
were published together. The Markdown and GitHub math checks passed for both files.
The proof on this page has the same source as the research version, with SHA-256
`74e2f73634b51226022bff77720d6b22c779e9f176be6a3592bed73136e3ac66`.
