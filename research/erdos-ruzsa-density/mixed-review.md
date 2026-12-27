# Scope and review of the modular counterexamples

OpenAI Codex developed these examples for Cinna Davis’s project on [Erdős’s question about the density of subset sums](https://github.com/1337isnot1337/solved-conjectures/issues/1813). I read [Ruzsa, p. 169, question (2)](https://www.impan.pl/shop/publication/transaction/download/product/107061#page=1) and compared the [later account by Hegyvári, Hennecart and Pach](https://arxiv.org/pdf/1902.02512#page=4).

## Which comparisons fail

The [two inequalities](https://github.com/1337isnot1337/solved-conjectures/issues/1813#issuecomment-8112386227) were proposed in this project as possible finite tools. The small cases tested there had passed. The following constructions use no search.

- [Allowing growing gaps](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-ruzsa-density/growing-gap.md) is a consequence of the [finite obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/db681ef04d28da40115b188a1f52db081c4c1c09/research/erdos-ruzsa-density/finite-obstruction.md). The initial lifts there can stay fixed while the final binary progression grows. The comparison fails by a fixed fraction of the possible loss throughout a band of moduli, even under a prescribed arbitrarily slowly diverging bound.
- [Gaps at most two](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-ruzsa-density/one-factor.md) uses the earlier rare set and the transfer through integer layers. The odd count modulus and explicit increasing labels replace the arbitrary lifts. In the first construction the relative effect stays large while the total fraction of holes goes to zero. In the second the total fraction of holes tends to one third while the relative effect goes to zero.

Neither example meets the simultaneous requirements of the [reduction for a fixed gap bound](https://github.com/1337isnot1337/solved-conjectures/blob/9ead8d42fcb1858564cd4cb53c95185129825d1d/research/erdos-ruzsa-density/modular-implication.md). A disproof of the original assertion would also require one infinite list.

## Priority and checks

On 27 December 2026 I followed up the [source and priority check for the reduction](https://github.com/1337isnot1337/solved-conjectures/blob/9ead8d42fcb1858564cd4cb53c95185129825d1d/research/erdos-ruzsa-density/hole-audit.md) with the current research branch, the issue discussion, and searches combining the names of Erdős and Ruzsa with modular density, least representatives, monotonicity, bounded gaps, finite sums and Hilbert cubes. I found no earlier resolution of the proposed comparisons. These searches do not establish priority.

Independent internal readers checked the following versions. The hashes are SHA-256.

- A Codex reader checked Sections 1–4 of the earlier finite obstruction, `bcf36ee7e0f0b2cc5d25e071735e288295e1edc141abaef6b9a380500886739c`. This included the two signs in the probability estimates, the common choice of the mask, the count ranges, the exclusion of carries and the passage to integer layers.
- A Gemini reader checked the deduction for growing gaps, `c951c3e8077c9d35b43df5f525a55e2452331e49adc5caf7e77fdf6f5c3c2e5a`, assuming that finite obstruction. The review covered the order of choices, uniform overshoot within each choice of the group, the modulus range and the size of both losses.
- A Codex reader checked both results with gaps at most two, `4abb7eaea9ec37aa39fe03774b76d71e41bd5fe8044a76098d3da36ba5ec9756`. The reader checked the probability estimates, strict labels, overshoot, carries, margins at precision $`o(1/M)`$, reflection and the least-lift argument. The reader caught a repeated passage in the draft and checked the corrected file.

The readings above found no remaining gap in the stated scopes. There is no external referee report or Lean formalization.
