# Relay channels, initial slope and exponential converse

**Status** Partial result on [ProofAtlas 129](https://www.proofatlas.ai/open-problems/#problem-capacity-of-the-general-discrete-memoryless-relay-channel). The full general relay capacity problem remains open.

**Source update.** The owner [withdrew the original deposit](https://zenodo.org/records/25173659) on 18 December. [Gökhan Mergen’s updated paper page](https://www.gokhanmergen.com/agentic-information-theory/papers/primitive-bsc-relay-disproof.html) gives unit slope in the symmetric case. Its remarks also state that the slope falls below one when the relay hears the noisier signal. The page explicitly excludes those remarks from its Lean coverage.

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves the slope theorem and both exponential converses and assumes no published theorem. Written proof with an author audit and a [second reading](https://github.com/1337isnot1337/solved-conjectures/pull/2471#issuecomment-7718431955) by another Codex worker. No external refereeing.

How much does a small noiseless link from the relay to the receiver help? With independent binary symmetric observations, each with crossover strictly between zero and one half, the answer depends on which terminal hears the cleaner signal. If the relay hears a noisier signal, its first bit is worth strictly less than one bit. This answers the strict-slope part of [Mergen’s Question 2 in Section VIII](https://doi.org/10.5281/zenodo.25173659). For example, with crossover probabilities 1/8 at the receiver and 1/4 at the relay, the gain is at most 4/9 times the relay rate at every rate.

More generally, suppose the relay marginal is a stochastic degradation of the direct channel. For independent observations given the input, the [theorem](PROOF.md) characterizes unit initial slope by a test on active input mixtures and relay row supports. When the test fails, one strict linear upper bound works for every block length. When it succeeds, a report about a rare change of input law suffices to approach unit slope.

For **every finite strictly causal relay channel**, we also give an [exponential converse at the two-auxiliary bound](TWO-AUXILIARIES.md) of El Gamal, Gohari and Nair. Above that bound, the probability of correct decoding decays exponentially in block length. A [separate variational bound](EXPONENT.md) gives a lower bound on the exponent at the one-auxiliary threshold, including for primitive channels. For the binary example this applies at every communication rate exceeding direct capacity plus 4/9 times the relay rate.

[Slope proof](PROOF.md) · [Variational exponent](EXPONENT.md) · [Two-auxiliary proof](TWO-AUXILIARIES.md) · [Scope and source audit](AUDIT.md) · [Campaign and progress](https://github.com/1337isnot1337/solved-conjectures/issues/2463)
