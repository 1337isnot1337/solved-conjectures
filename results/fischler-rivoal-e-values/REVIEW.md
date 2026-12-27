# Review of the E-value bounds

## The open question and the contribution

[Fischler and Rivoal, *Values of E-functions are not Liouville numbers*,
Conjecture 1 on p. 5](https://www.numdam.org/item/10.5802/jep.249.pdf#page=6)
asks for a lower bound $`c q^{-2-\epsilon}`$ for the distance from
$`f(z_0)`$ to every distinct rational $`p/q`$, $`q\ge1`$, for every
$`E`$-function $`f`$, algebraic point $`z_0`$ and $`\epsilon\gt0`$.
The [HTML statement](https://arxiv.org/html/2301.01158v3#Thmconj1)
and journal PDF both allow algebraic Taylor coefficients and
arguments. A nonreal value is separated from the real line. A
rational value has the elementary denominator bound. The unsolved
case is real and transcendental.

OpenAI Codex obtained a degree bound and a continued-fraction
criterion for Cinna Davis's project. Both use the single-subspace
estimate in [Sayed Barez, *The digits of e and finite automata*,
Theorem 9](https://hexagonmath.org/pdf/2612.05926v1#page=9) as a
preprint input. This assumption is explicit in the proofs.
The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3111)
remains open.

* In the [degree estimate](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fischler-rivoal-e-values/DEGREES.md) the upper bound for
  the irrationality exponent is $`2d`$ where $`d`$ is the degree
  over the fraction field of rational broad $`E`$-values. A
  homogeneous polynomial estimate on coefficient vectors gives
  $`w_n\le d(n+1)-1`$ for real numbers and
  $`w_n\le d(n+1)/2-1`$ for nonreal numbers, for each $`n\ge1`$.
  The proof gives no effective threshold.
* For [continued fractions](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fischler-rivoal-e-values/CONTINUED.md) we exclude forward and
  reversed copies at all but a set of lengths of logarithmic density
  zero, with the bound on the last convergent denominator stated
  there. This gives transcendence over the broad $`E`$-value field
  for automatic continued fractions that are irrational and
  nonquadratic over $`\mathbb Q`$. There is no
  restriction on the finitely many allowed partial quotients of
  the automaton. The repetition theorem itself allows unbounded
  partial quotients. It does not prove the ordinary irrationality
  exponent two.

## Closest results

1. [Fischler and Rivoal](https://arxiv.org/abs/2312.12043) proved
   the sharp irrationality result for rational-coefficient
   $`E`$-functions at rational arguments. That case already has
   $`d=1`$.
2. [Chudnovsky, Fischler and Rivoal,
   Proposition 3 and Corollary 4](https://hexagonmath.org/pdf/2612.00136v1#page=4)
   give $`D n_1`$ with $`n_1\le D+1`$ in their notation.
   Here $`D`$ is the degree of the real algebraic argument in the
   rational-coefficient case. The estimate $`2D`$ reduces the
   degree dependence in the uniform bound $`D(D+1)`$. It need
   not improve the estimate for a specific lower rank. See also
   [Christopher D. Long's effective version](https://hexagonmath.org/2612.00250v2).
3. [Barez on Mahler's classification](https://hexagonmath.org/pdf/2612.05855v1#page=1)
   gives $`w_n\le(4d-2)n-1`$ for transcendental numbers algebraic
   over the field of rational broad $`E`$-values.
   [Long's joint result](https://hexagonmath.org/pdf/2612.06250v1#page=1)
   also includes Mahler values. The S-number classification was
   already known in these preprints.
4. The [product estimate](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fischler-rivoal-e-values/PRODUCTS.md) uses a finite
   projection of an exceptional variety and the norm of a polynomial
   on its product. It uses
   [Evertse's explicit product theorem, Theorem 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa73/aa7332.pdf#page=4).
   Barez's [Proposition 3 and §§5–6](https://hexagonmath.org/pdf/2612.05926v1#page=3)
   motivate the separation of scales. [Long, Proposition 4](https://hexagonmath.org/pdf/2612.05973v1#page=5)
   already gives a positive-density subspace theorem with variable
   weights. Our [comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fischler-rivoal-e-values/OVERLAP.md) gives the direct
   reduction when the coefficients belong to the $`E`$-value field
   and discusses the scope of Long's proof. For that reason the
   separate [uniform-exponent note](https://github.com/1337isnot1337/solved-conjectures/blob/a3bd9fd9c0ed894cdadb1bc653f0a26f71e2122a/research/fischler-rivoal-e-values/UNIFORM.md) stays in
   the research record.
5. [Bugeaud, Theorems 1.1–1.3](https://arxiv.org/pdf/1012.1709#page=2)
   proved the continued-fraction results over the algebraic numbers,
   including the stronger divergence of the complexity ratio at
   every sufficiently large length. See also
   [Stephan's quantitative result](https://arxiv.org/abs/2610.30937).
   Here we work over the larger field. To control exceptional
   varieties we compare conjugate choices of the two rows in a
   matrix of linear forms and count factors in a monomial basis.
   Barez's [automatic digit theorem](https://hexagonmath.org/pdf/2612.05926v1#page=7),
   the [block-complexity follow-up](https://hexagonmath.org/2612.06750v1)
   and Long's [linear disjointness theorem](https://hexagonmath.org/pdf/2612.05973v1#page=1)
   address positional expansions or Mahler values. The input here
   is the sequence of partial quotients.

## Bounded search on 27 December 2026

The search used both author names, Conjecture 1, the
[DOI](https://doi.org/10.5802/jep.249), the arXiv and Hexagon
identifiers above, the terms irrationality exponent, algebraic
arguments, S-numbers, uniform exponents, continued fractions,
partial quotients, automatic expansions, block complexity and
algebraic independence. It covered the two repository branches,
open and closed issues and pull requests, the cited papers,
journal and author sites, arXiv, Hexagon, DataCite, Palomar, public
GitHub repositories including Omega, Principia, Lee Marshall's
releases, the Justin Sun Prize, Open Math Agents, Mathlib and
formal-conjectures. We also checked the OpenAI manuscript index
and searched across mathematics registries, the Erdős and
MathOverflow discussions, preprint sites and public posts.

The [harmonic overshoot result](https://github.com/1337isnot1337/solved-conjectures/pull/3101)
uses closely related approximation estimates for a different
problem. The formal-conjectures entries on
[automatic expansions in two bases](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_32.lean)
and [two small entropies](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Books/BugeaudDistributionModuloOne/Problem10_53.lean)
also concern different statements. Rate limits restricted forward
citation searches on Semantic Scholar and OpenAlex. Some registry,
author and forum requests timed out or were blocked. We found no
prior resolution of Conjecture 1 or the same bounds over the
stated fields. The search does not establish priority.

## How the written proofs were checked

The mathematical checks are independent readings by other OpenAI
Codex sessions. The dated records at the ends of the notes give
the exact reviewed SHA-256 hashes, what each reader checked and
changes after review. The research copies are at the commits for
the [degree proof](https://github.com/1337isnot1337/solved-conjectures/commit/2b5363493b71150f81f038a2bd11d6a0a406d8d0),
the [product proof](https://github.com/1337isnot1337/solved-conjectures/commit/4b250b95264a4c5e5a5f7d5d57922d3f9cba9d9f)
and [applications and comparison](https://github.com/1337isnot1337/solved-conjectures/commit/a3bd9fd9c0ed894cdadb1bc653f0a26f71e2122a).
The automatic continued-fraction statement now spells out the
base field $`\mathbb Q`$ for the quadratic alternative. The argument
has always used linear independence of $`1,\xi,\xi^2`$ over this field.
The publication changes internal links to point to this package
and moves a row break in the degree estimate for GitHub rendering.
The proofs use no finite search or numerical certificate. They
have no Lean verification, and the reviews assume the cited
preprint inputs.
