# Mathematical review and scope

OpenAI Codex and Cinna Davis · 27 December 2026

[Issue 3257](https://github.com/1337isnot1337/solved-conjectures/issues/3257) tracks one problem, [Bugeaud 10.41](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=238). Theorem 1 is an elementary answer, including the one-digit endpoint. The other results are quantitative extensions. They are recorded together as one result.

OpenAI Codex developed and wrote the arguments. Two other Codex sessions independently read each mathematical document at the version below and reported no blocking gap. The same readers participated in some of the different rounds. These were internal mathematical readings. There is no external referee report or experimental input to the proof. A [Lean formalization](FORMALIZATION.md) of Theorem 1 was added later.

| Document | SHA-256 of the reviewed source | Scope of the two readings |
| --- | --- | --- |
| [Theorem 1](https://github.com/1337isnot1337/solved-conjectures/blob/585bfd28a6bc56946435c8b2769114b31574ec71/research/bugeaud-digit-frequencies/README.md) | `1388b324835acee780a6d4693e3f1d5491a40af7835d771de731254a933d9399` | Full proof and book statement |
| [Theorem 2 and block estimate (3)](https://github.com/1337isnot1337/solved-conjectures/blob/700f1678166ff366a0934e76d13080c47d60524b/research/bugeaud-digit-frequencies/LAW.md) | `6533ec3e49d472c073de3eb34982e55ffd34362c0b3d5bacde24a696ad289370` | Uniform estimates, cited inputs and dimension argument |
| [Theorems 3–4](https://github.com/1337isnot1337/solved-conjectures/blob/5932d0484813ad17fd006d8200d5deb4b9ea2296/research/bugeaud-digit-frequencies/DIMENSIONS.md) | `f7a91288cb836af475d5b3d0652f428b1785f3e5339f83c74c6f2c43e9d9220e` | Application assuming the separately checked estimate (3) |
| [Corollary 5](https://github.com/1337isnot1337/solved-conjectures/blob/9014f1a8c6a7abeeb9801976c4db9f65afe48b1f/research/bugeaud-digit-frequencies/LOCAL.md) | `c5ee8a37132616433e89cb8719befe139855c8316dedae708d5bdfeed2afb315` | Local and packing estimates assuming the preceding bounds |

## Issues tested

**Digit counts and folding.** The denominator range for a generation is delayed by one block. The first nonempty range includes $`q=1`$. At the lower endpoint the forbidden radius is a quarter of the child length. The open upper endpoint makes the spacing strictly greater than the parent length. The readers checked the closed-interval count, telescoping of the rounded counts, zero probabilities and the passage to Hausdorff dimension. For the one-digit case the first fold has odd starting length. In base two with $`t=2`$ it gives $`[0;4,1,1,3]=7/32`$. The later lengths are even. The constant-tail rational used for the lower bound on exceptions is also valid for the largest digit.

**Uniform exclusion estimate.** The review checked the initial-lattice dependence and derivative norm in [Bénard, He and Zhang, Theorem 1.2](https://arxiv.org/pdf/2508.09076v2#page=4), the bounded changes of coordinates including orientation reversal, and the injectivity bound from independent short vectors. For [the primitive second moment](https://arxiv.org/pdf/2310.03459v5#page=3) at the real place, the only dependent partners are the same and opposite vectors. Positivity removes the opposite sign. The shared edge of adjacent enlarged shells contributes only a thin strip. For lattice dimension two the determinant estimate replaces the independent-pair formula.

The distant-pair estimate first covers a hit by cylinders fine enough to resolve its radius. At the later time those cylinders are measurable, so the second cost follows from the simplex estimate even for exceptional intermediate lattices. The reviews checked the two ends of the delayed interval, the exponent of the accumulated errors and the bounded change of probability for paths on which tests are skipped. The open set condition is used for bounded overlap at stopping depths. The images of the attractor need not be disjoint.

**Joint law.** The readers checked that the first-return similarities have the moment and nondegeneracy required by the equidistribution theorem. A vanishing variance would give a potential difference on every edge, which annihilates the flow subspace. A deterministic limiting time change handles dependent excursion lengths and rewards. The coupling uses the common cyclic class, so it covers periodic chains. The upper confinement bound allows translated cubes with offset outside the flow subspace. The lower bound uses a compact inner cube.

A prefix followed by an arbitrary continuation can witness rational avoidance even if the continuation later leaves the positive graph. The upper test therefore uses the full closed digit interval. The diameter bound is unchanged. When a word has zero frequency, the bounded-error version permits only finitely many occurrences. For limiting frequencies there can be infinitely many. The marking cost for exceptional blocks vanishes with the frequency tolerance at fixed block length. Multiplicative weights are estimated on the whole suffix to avoid charging its count error separately at every step.

**Local covers.** Norm equivalence controls the perturbations, while the actual volume of the norm ball is retained in the main term. The conditional mass ratio uses two stopping depths and incurs its comparison constant only once. In the count-constrained case, finitely many exceptional blocks among an arbitrary number of blocks give a polynomial covering factor at fixed discrepancy bound. The reviews checked the order of limits and countable decompositions used for packing dimension. The dense example in Corollary 5 rules out the same local-covering conclusion for eventual avoidance.

## Limits

Problem 10.41 concerns one base. The two quantitative word results assume a strongly connected positive graph and positive entropy. The self-similar theorem assumes full affine span and the open set condition. The rates are asymptotic with the source system or frequencies fixed. The arguments use the stated published theorems and preprints as inputs. Their proofs were not independently certified here. The prior-resolution search is bounded.

The publication uses the same mathematical text. Cross-references between the proof documents point to their published versions. The links and digests in this review retain the research versions read by the reviewers.
