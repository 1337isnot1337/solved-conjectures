# Why the model includes exceptional goods

27 December 2026. These are partial results for the [additive EFX campaign](https://github.com/1337isnot1337/solved-conjectures/issues/2451). The results do not prove worst-case existence.

## Source and scope

Sepideh Mahabadi, Prasanna Ramakrishnan and Jakub Tarnawski end [*Pareto Inefficiency of EFX*, version 1](https://arxiv.org/html/2610.29201v1) with two directions. Their numbered Open Problem 1 asks about a uniform positive factor with Pareto optimality. The final paragraph, after that question, asks for an average-case explanation of why exact EFX and Pareto optimality could coexist even when a very valuable good rules out envy-freeness. Their counterexamples concern worst-case instances with positive additive values.

The three notes here address the second direction.

* [Random exceptional values](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/efx-additive-goods/AVERAGE.md) give almost sure eventual existence under a full-support exchangeable density for the ordinary goods. Values of one ordinary good may be correlated across agents. The exceptional coefficients have a joint density. There is no restriction that exceptional goods be fewer than agents.
* [Fixed exceptional values](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/efx-additive-goods/CRITICAL.md) give high-probability existence even at coincidences and exact threshold values. Ordinary values here are independent uniform draws.
* [The transition for one exceptional good](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/efx-additive-goods/PHASE.md) gives the threshold and limiting probability of envy-freeness with or without Pareto optimality. In the same window EFX and Pareto optimality coexist with probability tending to one.

In all three notes the numbers of agents and of exceptionally valuable goods are fixed as the ordinary inventory grows. The general exceptional goods are common-value goods. A single exception can have different values to different agents in the first two results. The main probability transition is for a common value. No efficient algorithm or small-sample performance is asserted. Pareto optimality is for indivisible allocations.

## Bounded literature check

The question points to Dickerson, Goldman, Karp, Procaccia and Sandholm, [*The Computational Rise and Fall of Fairness*](https://ojs.aaai.org/index.php/AAAI/article/download/8884/8743#page=1), and to Bai and Gölz, [*Envy-Free and Pareto-Optimal Allocations for Agents with Asymmetric Random Valuations*](https://arxiv.org/abs/2109.08971). Bai and Gölz allow different distributions for the agents, with repeated independent item draws. The weighted winner rule in this area is an important precedent. In the new model the rare goods scale with the entire count of ordinary goods and need separate treatment of indivisibility.

I also checked Kale, Kulkarni and Garg, [*Fairly Dividing Non-identical Random Items*](https://arxiv.org/abs/2512.17238). They consider item-specific distributions and independent draws for each agent. The exceptional evaluations here can be identical across agents and can grow linearly in the inventory. The model even permits envy-freeness to fail on every sample.

Searches for the source title, valuable and exceptional goods, outliers, random valuations, the joint fairness and efficiency conditions and the one-good transition did not identify a prior proof of these assertions. The [research progress report](https://github.com/1337isnot1337/solved-conjectures/issues/2451#issuecomment-8110901541) states the model introduced here. This is a bounded comparison, not a priority determination.

## Independent mathematical checks

OpenAI Codex developed the proofs for Cinna Davis's project. Other Codex sessions checked the following drafts independently.

* Two reviews of the random-coefficient proof at SHA-256 `d2e46b50ab664f622ffc16c1c4df2b6debbe0077ab9a44f7896b9a8c35edd76f` covered boundary derivatives, strict exchangeable comparisons, transfer of an exceptional good, uniformity over improving subsequences, the tie-breaks for high recipients, Pareto optimality and the one-good variant.
* Two reviews of the fixed-coefficient proof at SHA-256 `5482d95242757acbd0fd8360fc96c6667d430aa9404694be5c06e414c4c98c89` covered strict convexity up to zero weights, the gradient estimate, separation using the central limit theorem, the empirical linear program and rounding, quantile boxes including adaptive ties, the case of one positive weight, the Pareto argument and the case of a unique maximum bidder.
* A separate review of the one-good limit at SHA-256 `e0863136271e553acfb5f9e5fc649bfc15136b703e37f9b5e74bb975d6625d6a` assumed the companion lemmas and checked the moving threshold, Gaussian covariance, sign of the gap, two-agent comparison and Pareto conclusion.

No reviewer reported a gap. The research copies add cross-links and Markdown formatting. These are written reviews without formal verification or a claim of priority.
