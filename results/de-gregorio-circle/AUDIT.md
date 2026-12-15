# Sources, scope and checks

## Question and prior work

The target is smooth global regularity for every real smooth periodic initial vorticity in [Chen, JEMS 27 (2025), equation (1.2)](https://ems.press/content/serial-article-files/50203). Period rescaling and translation of the velocity frame leave this question unchanged. [ProofAtlas rank 475](https://www.proofatlas.ai/open-problems/#problem-global-regularity-of-the-de-gregorio-model-on-the-circle) in v36, correction 5, places no mean or sign restriction on the data. The sign of the velocity derivative in both arguments uses the Hilbert transform with multiplier negative imaginary unit times frequency sign.

* [Chen](https://arxiv.org/abs/2107.04777) proves smooth regularity in a sign and symmetry class. His periodic blowup examples use lower regularity. Real-line blowup is a different domain.
* [Hou, Qin and Song, v1, Propositions 3.1 and 3.2](https://arxiv.org/html/2611.36523v1#S3) supply the local and continuation statements for arbitrary mean. Their blowup range strictly below transport coefficient one does not include the De Gregorio value.
* [Sun, *Global regularity for periodic De Gregorio flows with a unique zero of positive strain*, v1](https://hexagonmath.org/2612.00816v1) gives the mean-zero trajectory selection, pressure and flux identities, interpolation, and split-tail formulas. The pressure argument here uses the identity before the principal mixed terms are discarded. The arc argument uses the resulting static inequality only on a corrected profile with a nonnegative primitive.
* [Sun, *Weak sign arcs and global regularity for periodic De Gregorio flows*, v1](https://hexagonmath.org/2612.01647v1) proves unconditional regularity for two weak sign arcs with zero mean. The arbitrary-mean finite-partition criteria in that paper involve absolute strain at transitions or averages of absolute vorticity. Here the [arc criterion](ARCS.md) needs only the minority arc length in its purely geometric version, and the [single-zero condition](PROOF.md) requires no finite partition.

The source texts from the two Hexagon deposits matched their published SHA-256 values, respectively `4ae87a96826a01a814a900dac2c60ebb122c8dbdd63dbe6c396c59703d6c4cf3` and `e9d14c0e9eadea2ae89286e4d75272425b896743e490e0934b9fb6795dac68da`.

## Bounded overlap screen

On 14 December 2026 the search covered the name De Gregorio, the generalized Constantin–Lax–Majda equation at transport coefficient one, periodic smooth blowup, primitive minima, positive strain, sign arcs, continuation and collapse. I checked both branch indices, research paths, issue and pull request matches, arXiv, OpenAlex and Semantic Scholar citations of Chen, DataCite, Hexagon, Palomar, OpenAI’s manuscript index and indexed code and issue records. These included TrureTuring, Principia, Mathlib, Formal Conjectures, Open Math Agents, Formalpedia and the Justin Sun Prize. Searches of the other [prior-art venues](../../docs/prior-art-venues.md) were limited to public records and indexed pages. The [earlier ProofAtlas notes, then numbered 499](https://github.com/VictorLiwentao/proofatlas-research-notes/tree/main/problems/499) concern the complex-time Taylor radius. That radius alone cannot detect loss of real-time smoothness.

I found no earlier proof of these concentration statements in the inspected material. This is a bounded check with no priority guarantee.

## Author checks

The two research checkpoints were [b9c6e8e30](https://github.com/1337isnot1337/solved-conjectures/tree/b9c6e8e30ec5f7dfd7958b99306004dc54150059/research/de-gregorio-circle) and [dedacc1e8](https://github.com/1337isnot1337/solved-conjectures/tree/dedacc1e80bacbbb32843137d153d940d6baaa2b/research/de-gregorio-circle).

1. The mean term in the time-change calculation has coefficient one quarter. The rescaled quadratic forcing is nonnegative. The estimate at the selected label uses the same zero throughout the final interval.
2. The low mixed kernel is controlled by the Schur test and the weighted square norm from the Fourier pressure. The high kernel uses the positive side for the power weight and only the negative side for the unweighted integral. The pressure is subtracted with the sign fixed by the strain equation.
3. In the arc argument the bump can fall on either side of the upward transition. The flux estimate uses the possible positive part of the primitive difference across the coordinate cut. The far-field cancellation is needed for a bound uniform in the moment order.
4. The time comparisons choose the initial comparison time first, then the exponent. They keep that exponent fixed through the terminal limit.

As a sign check, Fourier quadrature on two profiles with opposite bump placements compared the cotangent strain identity, integration by parts for the moment, the flux increment and the mixed kernel at 4,096, 8,192 and 16,384 grid points. The largest absolute discrepancy on the finest grid was below 0.0000013. The mathematical argument uses none of these numerical values.

No independent mathematical review, external refereeing or Lean verification is claimed. The owner’s temporary review exception applies. These are partial results, with no change in the count of solved conjectures.
