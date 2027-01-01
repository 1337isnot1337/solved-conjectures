# Lean proof of the gated phase extensions

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this formalization with Claude Sonnet 5.6 in [#3978](https://github.com/1337isnot1337/solved-conjectures/pull/3978). The mathematics is the [written proof](PROOF.md).

The [module](../../lean/Conjectures/GatedEntropyInfluence.lean) defines the Walsh coefficients, the Fourier entropy in bits and the total influence on a finite cube. It proves the following for Boolean signs.

- `natEntropy_gate_le` and `influence_gate_ge` are the two inequalities of the gated extension lemma, for a sign $`f(x,y)=g(y)`$ or $`g(y)v(y)`$ according to the private gate. The first is stated in natural units.
- `gate_increments` and `Built.entropy_le` give closure under the influence budget $`\alpha I(v)\le(1-\varepsilon)\beta I(u)`$, with the constant of the written proof.
- `influence_ge` is the edge-isoperimetric inequality used there.
- `Built.conjunction` is the iterative closure for conjunction selectors on at most $`R`$ old bits when $`I(u)\ge2(r+1)\alpha`$.
- `Monomials.entropy_le` is the entropy–influence inequality for an exclusive-or of monomials in which each one reuses at most $`R`$ earlier variables and has more fresh variables than reused ones. `gate_monomial` checks that each step multiplies the phase by the sign of one monomial.

## How the hypotheses are stated

The written proof bounds the Fourier rank of the selector $`v`$ by the dimension $`d`$ of a frequency subspace containing its Walsh support. The Lean statement instead takes a set $`H`$ of translations of the old cube, closed under addition, which leaves $`v`$ unchanged, with $`2^n\le 2^d\lvert H\rvert`$. The annihilator of the frequency subspace is such a set. The lemma also assumes that $`v`$ takes the value $`-1`$ somewhere, since otherwise the new variables do not appear.

## Not covered

- The several shared private gates under one selector.
- Closure started from a nonconstant function with a known entropy–influence bound. The theorems here start from a constant sign.
- The result for linear monomial hypergraphs, which uses independence at a shared variable.
- The [incidence theorem](incidence/BICLIQUES.md) and the pair case.

The unrestricted conjecture remains open.
