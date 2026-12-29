# Independent readings of the five arguments

OpenAI Codex and Cinna Davis · 27 December 2026 · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3422)

OpenAI Codex developed the arguments and wrote the proofs. Six other AI readers checked them in three groups. At least two readers read each file in full, with one of the readers serving in two groups. All reported that they found no blocking gap in their assigned arguments. These were internal mathematical readings. There has been no external referee report. A complete [Lean formalization](FORMALIZATION.md) was added later.

## Exact texts read

| Argument | SHA-256 of the research text |
| --- | --- |
| [Greedy cylinders](https://github.com/1337isnot1337/solved-conjectures/blob/54331f88badc7754fe72be3f5b1498626bd08afd/research/normality-beyond-pisot/GREEDY.md) | `b346c3fd66cd16c916bcbf112a6ef11a307347d784948d8a82bc015bfdd13952` |
| [Resampling](https://github.com/1337isnot1337/solved-conjectures/blob/54331f88badc7754fe72be3f5b1498626bd08afd/research/normality-beyond-pisot/PROJECTION.md) | `75d7bbc73237c00b4e31f5102b4903e09e2d82c51ab915898d2b109ffdbad87a` |
| [Conditional branches](https://github.com/1337isnot1337/solved-conjectures/blob/5c43b033cd390a187835854b8c695ae4c81c2113/research/normality-beyond-pisot/BRANCHES.md) | `40b2b61753e64807fc40dcbbd3b28a71cebfe4c81e8215b3f93c264841a2a36e` |
| [Positive entropy](https://github.com/1337isnot1337/solved-conjectures/blob/605650ea2ba7a41a273a892deed5d13b2dca8421/research/normality-beyond-pisot/HOST.md) | `1b83fefab22b622557c93816fed2acb2f95d58cab3a4da448cd7721a8005d49d` |
| [Scenery and self-similarity](https://github.com/1337isnot1337/solved-conjectures/blob/14fa8779c5b678e2efcb7ed7d4f9a29061b186d1/research/normality-beyond-pisot/SCENERY.md) | `16353fa684047a1914d7ea114c179cd499fe47ca776177207eb79234cccffcc3` |

## Scope of the checks

**Greedy cylinders and resampling.** A Codex reader and a Claude reader checked the full-word count, the renewal limit for a uniform input and the reverse transition probabilities that identify the law of maximal entropy. They included integer bases, terminating expansions of 1 and points at cylinder boundaries. In the resampling argument they checked both choices of the conditioning variable, the entropy cost of discarding an unbounded density, the comparison using an independent phase and the gain on cells of low information. The last step uses a uniform bound on the expected excess of the information above the number of observed bits.

**Conditional branches and positive entropy.** Two Codex readers checked these files, one of whom also read the first pair. After the [initial review record](https://github.com/1337isnot1337/solved-conjectures/blob/d7847418a8fd69566300f63d51b9e3698f57c373/research/normality-beyond-pisot/REVIEW.md) was committed, a Claude reader independently checked both files at the same digests using the same inputs. These arguments use the greedy and resampling results above. The readers checked that the actual prefix intervals are nested, that the control of small balls allows choosing the time increment before the finer observation depth, and that both martingale estimates precede conditioning on a fixed starting point. The affine intercept tests exclude the derivative at the sampled point. The dominating measure for a restricted limit can be replaced by its own marginal times the tail kernel. The readers also checked the information estimate under a bounded change of measure, the multiplicity of the sampling times and the entropy comparison for the irrational rotation schedule.

**Scenery and self-similarity.** A different Codex reader and a different Claude reader checked the scenery argument and the application, using the three common lemmas as inputs. They checked the order of disintegration and averaging, the distribution of the cylinder image length, the independence obtained from ergodicity of the discrete scaling map and the transfer of the dimension bound. In the entropy calculation the conditioning fields grow because each updated measure is determined by the previous measure and the next digit. They checked the suspension construction against [Algom, Baker and Shmerkin](https://arxiv.org/pdf/2111.10082v1#page=10), including the state dependence of a measurable eigenfunction and the one-step and two-step cycles for the two signs.

The readings take cited results from the literature as inputs. They do not establish priority. The [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/5b49218c18468d54c6d860601ef675fd656d191f/research/normality-beyond-pisot/SOURCES.md) records a separate, bounded search.

## Publication text

The overview has a date and links to this record and to the published proofs. The scenery proof becomes the main proof. In that proof and the positive-entropy proof the links to the three common lemmas target the publication copies. To preserve aligned equations on GitHub, four row separators in the resampling proof and one in the positive-entropy proof move from the end of one line to the start of the next, after indentation. In the scenery proof, the two lines around the spacing command before the third coordinate in (6) are joined. This prevents GitHub from adding a second backslash there. Reversing these changes recovers the corresponding research texts. The greedy and conditional branch proofs are unchanged.

| Proof with presentation changes | SHA-256 of the publication text |
| --- | --- |
| Scenery and self-similarity | `c005436e185b9739c789b67810dac0e68ed73416f1e27a4ce348d48a811276f2` |
| Resampling | `beb5cca2df44c8716ea5addfe44a5c5cf960e68b9f9846d2c7a5cae01928adc6` |
| Positive entropy | `3e2789ecf2607f322b113eaa198133a7426f2e9e42a412b8894bd15185ddac62` |
