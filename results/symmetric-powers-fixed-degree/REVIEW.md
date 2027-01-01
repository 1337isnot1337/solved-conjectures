# Review of the fixed-degree theorem

Two independent internal readers checked the written argument in the [research commit](https://github.com/1337isnot1337/solved-conjectures/commit/6557029d18bb3d20efacac721535aa646699c930). The readings were separate. Both concerned a bound for each degree. Neither claims an explicit bound or an algorithm uniform in the degree.

## Local lemma

One reader checked the whole [local transfer argument](https://github.com/1337isnot1337/solved-conjectures/blob/6557029d18bb3d20efacac721535aa646699c930/research/symmetric-powers-fixed-degree/LOCAL.md), SHA-256 `4e35908b9f537ef8433f5f97f57d5f7593adff284bb9ada27cf9a773ec931cac`. The reader verified the direction of the rescaling in the two bases, the valuation increase along a path, the assignment of levels to Jordan chains and the product of the successive invertible maps. The reading covered the uniform inverse in the convergent Newton process, the change of lattice to the ring of integers, the integral flag and the cyclic module when limiting factors coincide.

## Global argument

Another reader checked the whole [global proof](https://github.com/1337isnot1337/solved-conjectures/blob/6557029d18bb3d20efacac721535aa646699c930/research/symmetric-powers-fixed-degree/PROOF.md), SHA-256 `72bf0d6f139ae9c8e9abb5f5502676d15f2bb18b2bec320120af113bccb08883`, taking the exact statement of the local lemma as input. The reader compared the hypotheses and norm in [Einsiedler, Lindenstrauss, Mohammadi and Wieser, Theorem 1.1](https://arxiv.org/pdf/2503.21068#page=4) and the test function in [Elgamal, §6](https://arxiv.org/pdf/2612.22046v2#page=7).

This reading covered the precision chosen before fixing a realization, adjoints on the self-dual lattice, uniform index at the finitely many exceptional primes and the regular summand at all others. It also covered the trace forms and spin lift, the intermediate Lie algebras, and the simultaneous reduction of the lattice and its multiplier order to a finite list. Neither reader found an unresolved proof gap.

## Checks by hand

* In the nilpotent approximation $`w=et`$ gives $`e(w-t+1)-(e-1)w=e`$. No path of $`e`$ retained entries can have all its factors nonzero. This also handles $`e=1`$.
* If two monic factors both tend to $`X`$, the diagonal matrix with entries tending to zero may lose its minimal degree at the limit. One nonzero upper-right entry, however small, restores degree two at the limit. The flag proof uses this freedom for arbitrary coincidences.
* At a bad prime the enlargement loses at most $`l`$ powers of $`p`$. The two changes of basis cost at most $`2k`$ more. An error in $`p^{l+2k}`$ on the enlarged lattice therefore becomes integral on the original lattice. At almost all primes the rational action itself can serve as the local representative, since the generator already preserves the lattice and the order is maximal.
* In §4 of the proof, if $`J`$ and $`D`$ are fixed, the quotient of $`D\cap\mathop{\mathrm{End}}_{\mathbb Z} J`$ by $`D\cap\eta_i(R_i)`$ injects into $`A_i/R_i`$ under $`\eta_i^{-1}`$. Thus the bounded index controls the intersection even when $`R_i`$ varies.

These are written arguments. They use no computational certificate. There is no external referee report. A partial [Lean formalization](FORMALIZATION.md) came later.
