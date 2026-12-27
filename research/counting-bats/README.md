# Counting walkers from the return times of an unknown recurrent chain

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3638)

**Question.** Several independent walkers start at the same state of a recurrent chain and move with the same clock. An observer sees only the times at which that state is occupied. For simple random walk on an infinite recurrent graph, Itai Benjamini and Gady Kozma, [*Counting bats*](https://arxiv.org/abs/1304.3149) (2013), show that one rule, the same for all graphs, finds the number of walkers almost surely. They ask on page 1:

> We do not know if reversibility is important (it is definitely used in our proof). So we ask: is there an algorithm that gives the right number of walkers for any recurrent Markov chain, without knowledge of the Markov chain?

**Answer.** Not for every recurrent chain, but for every null recurrent chain. Reversibility is not needed. All exceptions are known.

| Chain | Can the number of walkers be found? |
|---|---|
| null recurrent | Yes, by one rule for all such chains |
| positive recurrent, return time geometric up to a period | No. Two walkers with success probability 1/2 look like one walker with success probability 3/4 |
| positive recurrent, return law in an explicit family $`f_{q,s}`$ | No. $`2M`$ walkers look like $`M`$ walkers with another return law |
| every other positive recurrent chain | Yes, by one rule, which also covers the null recurrent chains |

**The unexpected case.** The union of two independent copies of a renewal set is usually not a renewal set. For geometric gaps it is, and there is a second family. For example, let the return law have $`f(1)=13/20`$, $`f(2)=37/400`$ and $`f(n)=\frac9{20}f(n-1)+\frac1{10}f(n-2)`$. The union of two independent stationary copies is again a renewal set. The union of three is not. The reason is that the probabilities of avoiding a finite set are products of $`2\times2`$ matrices that contain a reflection, and the symmetric square of a reflection is again the identity minus a matrix of rank one.

**Ideas of the proof.**

- *Null recurrent chains.* If $`U(t)`$ is the expected number of returns up to time $`t`$, the sum of $`1/U(r)`$ over the return times $`r\le t`$ of one walker is asymptotic to $`\sum_{r\le t}u_r/U(r)`$, for every recurrent chain. Coincidences of two walkers do not matter because $`u_r\to0`$. The sequence $`u`$ can itself be read off from the observed set.
- *Positive recurrent chains.* If two situations cannot be told apart, then the avoidance function of one renewal set is a power $`\lambda`$ of the avoidance function of another. Comparing three points gives a functional equation, and its analytic solutions exist only for $`\lambda=2`$ apart from the geometric laws.

**Files.** [PROOF.md](PROOF.md) contains the theorem with full proofs. `check_union.py` confirms the special family in exact arithmetic on windows of length 8 and tests the parameter range. `check_algebra.py` (needs SymPy) checks one series expansion. The proof does not use the scripts.

**Scope.** Rules are measurable functions of the infinite observation, as in the original paper. Nothing is said about how long one has to watch.

**Status.** Written proof, checked by the author only. An independent proof review and a separate search for earlier answers are requested. No Lean proof.

**Related work.** Samuels (1974) and [Ferreira (2000)](https://doi.org/10.1016/S0304-4149(99)00095-2) study when a superposition of renewal processes is a renewal process. There, points that coincide are counted with multiplicity. Here only the union is seen.
