# Internal review of the spectral bound

On 27 December 2026 two independent OpenAI Codex readers checked the [strict spectral comparison](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/toeplitz-square-peg/spectral.md) at SHA-256 **78560e97da926e3c561f2ad7921c11a654703776be2460645c644f94bd695661**. Both found no blocker in the new implication assuming the cited Floer and limiting results.

One checked [Greene and Lobb, v3, Definition 2.6 and §2.7](https://arxiv.org/pdf/2404.05179v3#page=7), including the two endpoint supports, diagonal vanishing, the angle of the interpolation and the filtration direction. The reviewer suggested stating the restrictions on the almost complex structure separately from the tube condition on the perturbation.

The second reader checked Definitions 2.4–2.6 and 2.28, Lemmas 2.8 and 2.30 and the continuation argument. The uses of $`W/2`$ and $`M/2`$ in Lemma 2.10 and Definition 2.6 differ. For these endpoints the necessary stronger chord separation follows directly and persists under small perturbations, without invoking Lemma 2.10 for general data.

Both readers checked the transverse square insertion and analytic approximation, compact convergence of inverses, positivity of the derivative along the short arc in the transition, the small-time exclusion of new chords and transport of antipodal pairs. The normal retraction for nearby chords gives a preferred capping with vanishing area in the limit. The small base speed is chosen for each smooth approximant, while the contribution to the antipodal action from the separated band stays uniformly positive.

The posted version at SHA-256 **4fae741af514868033a8c41d5bbbb02e04022e6e06dcdd14bec6928de4569adc** makes the two different cutoff conditions and the direct separation argument explicit. It adds attribution for the analogous use of antipodes on the sheaf side. The mathematical construction is unchanged. The reviews assume the cited published results, including convergence of spectral invariants, and do not independently reprove them or establish priority.
