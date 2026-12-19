# Non-split moments and the short-period localization question

Source and interface screen, 1 December 2026. No new lower norm estimate.

## Yang, exact version and scope

Liyang Yang, *A Non-Split Motohashi Formula for Toric Periods over Number Fields*, [arXiv:2610.22728v2](https://arxiv.org/abs/2610.22728v2), 23 October 2026. Primary PDF SHA256: 6b0b78fddb1415b760bddcfdf3621853e5e4f12f07275f7ab543c041bb9ce503, 62 pages. The coordinator read HTML Sections 1.1–1.4, 2.5–2.6 including Theorem 2.3 and its displayed proof, Section 3.1 and Proposition 3.2 with its local computations. This is not a complete dependency audit of the paper.

Theorem 2.3 allows arbitrary quadratic extensions and initial character twists. It relates toric Fourier moments of two Eisenstein series to geometric, cuspidal, continuous and residual terms. The quantitative second-moment error depends on the base field. Theorem C requires a CM extension and a field-dependent threshold. Remark 1.6 identifies archimedean localization as an extra task outside CM. Proposition 3.2 uses spherical Gaussian tests; it is not our holomorphic genus section. The paper therefore offers a potential formula architecture, not the required bound on our genus multiplication operator.

## Khayutin, exact version and scope

Ilya Khayutin, *Non-vanishing of Class Group L-functions for Number Fields with a Small Regulator*, [arXiv:1901.06710v2](https://arxiv.org/abs/1901.06710v2), 15 September 2020. Primary PDF SHA256: 6682b7a5333ae4442a35ec949e600db9e5ef9932692526e040f51413368e9228, 13 pages. The coordinator read complete PDF pages 1–3 and 9–11: Theorem 1.1, the mechanism, Hecke's period formula and Proposition 4.1 with its proof. The approximate functional equation dependencies were not fully audited.

The theorem concerns the ordinary class group, absolute regulator and degree-dependent constants. Its principal-class period lower bound comes from cusp escape and a short integral vector. The proof controls the shape of the logarithmic unit lattice through successive minima. It does not replace the absolute regulator by our relative period, nor control the binary/genus product. A relative version would require a new argument and explicit constants.

## The exact research question left by these screens

The existing JP binary packet consists of h components with primitive positive real period L. Its actual compact line character has trivial monodromy under the positive unit beta. On each component the nonconstant Fourier frequencies are therefore integer multiples of 2 pi/L. This statement concerns that existing angular-trivial coefficient line. A toric test with nontrivial angular characters has an additional phase under beta, so its real frequencies lie in a shifted progression; a zero-frequency slice is not automatic. Short L controls the spacing, not that phase. The existing Sarnak/Abou Ali screen already records exponential archimedean weights; that observation is not new here.

A transfer must retain the actual finite CT vector, the angular character required by a holomorphic weight-two section at every definite real place, the norm-one versus quotient-torus map and its measures, and the specified SL2 determinant fiber. It must then identify a positive moment with the all-binary genus-mean operator. No such identification is proved. Discarding continuous or residual terms, replacing the whole toric spectrum by its zero-frequency slice, or assuming a field-uniform remainder would each introduce a gap.

The narrow next calculation is to determine the actual toric test transform and bound its nonzero-frequency tail with all field and source constants retained. Even successful localization would still require the source-matched genus-product lower bound.
