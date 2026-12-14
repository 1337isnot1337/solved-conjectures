# Initial capacity slope of primitive relay channels

**Status** Partial result on [ProofAtlas 129](https://www.proofatlas.ai/open-problems/#problem-capacity-of-the-general-discrete-memoryless-relay-channel). The full general relay capacity problem remains open.

**Lean status:** none. Written proof with an author audit, without independent review.

How much does a small noiseless link from the relay to the receiver help? With independent binary symmetric observations, each with crossover strictly between zero and one half, the answer depends on which terminal hears the cleaner signal. If the relay hears a noisier signal, its first bit is worth strictly less than one bit. This answers the strict-slope part of [Mergen’s Question 2 in Section VIII](https://doi.org/10.5281/zenodo.25173659). For example, with crossover probabilities 1/8 at the receiver and 1/4 at the relay, the gain is at most 8/13 times the relay rate at every rate.

More generally, suppose the relay marginal is a stochastic degradation of the direct channel and all relay transition probabilities are positive. For independent observations given the input, the [theorem](PROOF.md) characterizes unit initial slope by a test on mixtures of the direct channel’s active rows. When the test fails, one strict linear upper bound works for every block length. When it succeeds, a binary decision about a rare change of input law suffices to approach unit slope.

[Proof](PROOF.md) · [Scope and source audit](AUDIT.md) · [Campaign and progress](https://github.com/1337isnot1337/solved-conjectures/issues/2463)
