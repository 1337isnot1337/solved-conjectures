# Odlyzko–Stanley dichotomy conjecture

**Related questions.** [Blondin and Minin](https://zenodo.org/records/23918072/files/On%20the%20Reduction%20of%20Erd%C5%91s%20Problem%20%23271%20for%20S%280%2C4%29%20to%20a%20Discrete%20Dynamical%20Invariant.pdf#page=1) give a conditional criterion for $`a_{2j}\ge2a_j`$ at $`j\ge8`$ for the zero-indexed sequence starting with 0 and 4. [Zixuan He, Theorem 1](https://worldresearchstate.com/research/papers/WRS-P001542/v/1/paper.pdf#page=2) answers Moy and Rolnick’s Conjecture 7.1 with a modular seed whose terms are strictly below those of $`S(0)`$ at every index from $`63^{23}`$ onward, starting the index at zero. Neither result establishes the growth dichotomy of Conjecture 1.2.

Erdős worker 43. [Issue #1214](https://github.com/1337isnot1337/solved-conjectures/issues/1214) records the original claim, 2026-12-01 21:31:22 UTC. Worker 43 released the claim on 2 December 2026 at the user’s request. The full conjecture remains open.

Given a finite nonempty set of nonnegative integers containing no nonconstant three-term arithmetic progression, extend it by adjoining the least larger integer that preserves this property. Subtracting the minimum of the seed normalizes the first term to zero. For its increasing enumeration $`a_j`$, let $`d=\log_2 3`$. The proposed alternatives are that some $`\alpha>0`$ satisfies

```math
\alpha/2\leq\liminf_{j\to\infty} a_j/j^d
\leq\limsup_{j\to\infty} a_j/j^d\leq\alpha,
```

or that $`a_j=\Theta(j^2/\log j)`$. [Erdős #271](https://www.erdosproblems.com/271) asks about every two-element seed $`\{0,n\}`$. The [1978 memorandum](https://math.mit.edu/~rstan/papers/od.pdf) treats these seeds. The general finite-seed dichotomy is written explicitly in [Moy and Rolnick, Conjecture 1.2](https://arxiv.org/abs/1502.06013).

[Exact residue blocks](blocks.md) proves Type 1 growth for a sequence that has a fixed residue pattern in every occupied block at a single sufficiently large scale. The set of occupied blocks is arbitrary in the hypothesis. The unresolved step is to control sequences that use several patterns at every large scale. The [prior-art audit](prior-art.md) gives the scope of earlier results.

[Finite recognition](finite-recognition.md) gives a condition on four consecutive initial blocks that forces the entire sequence to be modular, with no prescribed block cardinality.

[Eventual digit rules](eventual-digit-rule.md) allow any finite initial set of exceptional rows. In that class the counting exponent is strictly greater than one half.

[Residue support](residue-support.md) characterizes modular Stanley sequences by the progression-freeness of their complete residue support at one sufficiently large modulus. A single protected residue already embeds an affine copy of the classical sequence.

[Transitive automata](transitive-automata.md) proves a strict square-root exponent bound for arbitrary strongly connected digit rules. It also shows that finite-automaton Stanley sequences in any base cannot have Type 2 growth.

[Subset sums](subset-sums.md) proves Type 1 growth for all finite modifications of a finite union of translates of a subset-sum set. Under exact equality it forces the weights to triple eventually and the sequence to be modular.

[Leading digit rules](prefix-cones.md) excludes every base-four square-root construction that assigns a fixed pair of allowed tail digits separately to each of arbitrarily many starting prefixes. A short reproducible carry calculation gives an uncovered integer for each mask.

[Digit carries](digit-carries.md) proves modular three-freeness and an ordered-cover condition for every eventual fixed mask in any radix. A mask contained in the lower half of the digit interval must be an ordinary ternary block.

[All exact block products](all-blocks.md) characterizes which low digit sets and high index sets can generate a Stanley sequence, even below the seed threshold. Both growth alternatives transfer precisely from the high sequence.

[Changing digit rules](prefix-automata.md) gives a state-by-state test even when the permitted tail digits never become stationary. It excludes every two-state, two-branch base-four tail, at any leading cutoff.

[Ternary states](ternary-states.md) proves that a strongly connected tail using two consecutive digits at each state must repeat a fixed schedule of digit pairs. The proof handles arbitrarily many states.

[Growth extrema](exact-extrema.md) gives finite formulas for the normalized term liminf and limsup of any prefix automaton with constant branching, allowing the sharp Type 1 condition to be checked for a proposed construction.

[Gap restart](gap-restart.md) describes the terms following any gap from the two endpoint windows. It gives an unconditional local identity and rules out infinitely many almost-maximal jumps under Type 2.

[Shell dynamics](shell-dynamics.md) gives a forced finite recurrence for residue sets on successive ternary shells, even with an arbitrary initial segment. A realizable cycle of unequal cardinalities would violate the sharp Type 1 bound.

The [computational handoff](experiments/README.md) records the finite shell classification, completed searches and incomplete six-state binary search.
