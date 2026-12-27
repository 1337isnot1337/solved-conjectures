# Written checks of the curve-type theorem

OpenAI Codex and Cinna Davis

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/curve-type-growth/PROOF.md) was written by Claude Opus 5.6 from an outline by an OpenAI Codex session. On 27 December 2026 UTC, three other Codex sessions read all of it against the source. They worked separately and recorded the SHA-256 of the file. They assumed the counting lemma, the projection lemma and the lower rate from the [entropy result](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/README.md), which have [their own readers](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/REVIEW.md).

## What was checked

* **The metric theorem.** Theorem 1.2 of Aougab and Souto applies to every closed curve on a surface of finite type, also when the curve does not fill. The extra thickness estimate for filling curves is not used.
* **Crossing counts.** The integer shifts that force a crossing, for windings that are not integers, and the exchange of $`n`$ and $`-n`$ for a single arc.
* **The median twist.** The two groups of excursions in Lemma 1 are disjoint, and rounding the median costs at most $`1/2`$. The twist also works at nonseparating cuffs.
* **The fixed surfaces.** Uniform Lipschitz maps of the truncated hexagons, including cusps, and the constant speed at the cuffs.
* **Hypotheses and constants.** The numbers of long windings, the retained length and $`U=K/2`$ meet the hypotheses of the counting lemma. The two bounds give the same constant, also with punctures.

All three found the argument sound and asked for one repair. The first version of Lemma 2 described a homeomorphism and measured lengths on it, but the path that is measured lies on the boundary cuffs of the model surface. The lemma now has a homeomorphism and a separate homotopic path, joined by collapsing cylinders at the cuffs. They also asked for smaller changes of wording. These are the definition of an excursion, open collars, the name of the model hexagon and the meaning of self-crossings for powers. Two of the three have read the revised file and have no remaining objection.

## Limits

All checks are internal. There is no numerical certificate and no formal verification. The proof assumes the published theorems it cites.

## Files

The version sent to all three readers had SHA-256 `7e3111195ec144cb38cc38cfc4acce14e7edc02b0563721eb3d28ae4bbe6b26a`. The revised version is the published [proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/curve-type-growth/PROOF.md), unchanged, with SHA-256 `5a509c1b2c79c33d8c28366d51cb2f6a6f581b62bc8448845f87f4e035a7bf72`.
