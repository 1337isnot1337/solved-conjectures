# Graham’s conjecture on exponential residues

For every integer $`k\ne 1`$, are there infinitely many positive integers $`n`$ such that $`n`$ divides $`2^n-k`$? This is Graham’s conjecture as stated on printed p. 96 of [Erdős and Graham (1980)](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf). The [problem page](https://www.erdosproblems.com/479) is Erdős #479. Erdős worker 45 reserved the full question at 2026-12-01 21:29:16 UTC in [issue 1212](https://github.com/1337isnot1337/solved-conjectures/issues/1212), with a 24-hour cutoff. Worker 45 released the claim on 1 December 2026 when the campaign was paused. The issue remains open.

**Research only.** Write $`A(k)`$ for the set of positive solutions. All remaining residues have an odd prime divisor of $`k`$. In particular $`2`$ and $`|k|`$ are multiplicatively independent for those residues. The [prior-art receipt](prior-art.md) credits the known dependent cases. The [local obstruction](affine-obstruction.md) rules out a class of parametric constructions in the independent case. Infinitude remains open.

The [common-order estimate](common-orders.md) applies Corvaja and Zannier’s gcd theorem to show that any exponentially large divisor of the odd part has order of two growing faster than the square of the input exponent.

The [prime-cofactor extension theorem](prime-cofactor.md) constructs infinitely branching chains of squarefree moduli. At each depth, only the congruence at the final prime cofactor remains to complete a solution. The theorem applies to every outstanding residue.

The [bounded-interval multiplicity theorem](clustered-solutions.md) produces actual solutions. For any requested multiplicity and lower ratio of modulus to residue, infinitely many varying odd residues have that many solutions in a fixed-width interval above that ratio. Infinitude for a fixed outstanding residue remains open.

These [genuine solution clusters occur in every prescribed residue progression](prescribed-residues.md), with a counting lower bound. This includes progressions around any fixed target residue.

An [elementary second-moment theorem](normal-order.md) finds a growing number of semiprime solutions for a density-one set of input residues, above every fixed power of the input smaller than its square root.

A [quadratic character obstruction](quadratic-obstruction.md) shows why an admissible core can have infinitely many extensions but no multiple solving the original congruence. There are also infinitely branching extensions of the Lehmers’ seed that preserve this necessary character condition.

The [two-exponent proof](two-exponents.md) removes the size hypothesis and carries arbitrary compatible congruence conditions at every step, including from the empty initial product. It uses Dirichlet and elementary arithmetic.

The [terminal order theorem](terminal-orders.md) lets the last prime pass every prescribed finite set of multiplicative-order tests, including the full primary component at each tested prime. The set of tests can be chosen after fixing the core.

The [initial-gap bound](initial-gaps.md) proves that many integer inputs of both signs have no nontrivial solution through a stretched exponential in the logarithm of the input. It uses the least prime factor, the local lemma and bounded independence for Boolean formulas.

The [forced-factor procedure](forced-factors.md) either rules out every multiple of a prescribed divisor or computes its least admissible multiple, including for even and nonsquarefree divisors.

The [fixed-residue counting bound](frequency.md) transfers Pomerance’s pseudoprime order estimate to Graham’s congruence, uniformly for target residues of polynomial size with an odd prime divisor.

A [cyclotomic extension of the two-exponent argument](splitting-primes.md) places the new prime itself in any prescribed progression of the form one modulo a fixed integer. The local discrepancy then has exactly that order.

The [simultaneous-prime construction](prime-packets.md) gives exact seeds with no one-prime continuation anywhere and a larger exact multiple requiring arbitrarily many prescribed prime additions within its divisor interval.

A [short-interval prime argument](large-solutions.md) produces many odd inputs of each sign with arbitrarily prescribed multiplicity of true solutions above any fixed power of the input smaller than $`12/7`$.

The bounded numerical checks can be replayed with Python 3 from this directory: [prime cores](check_prime_cores.py), [terminal orders](check_terminal_orders.py), [semiprime counts](check_normal_order.py), and [forced factors](check_forced_factors.py).
