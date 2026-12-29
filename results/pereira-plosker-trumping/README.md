# Pereira–Plosker's trumping conjecture at a boundary zero

[Proof](PROOF.md) · [Counterexamples](counterexample.md) · [Dini estimate](dini.md) · [Catalyst entropy](catalysts.md) · [Sources and checks](audit.md) · [Issue 96](https://github.com/1337isnot1337/solved-conjectures/issues/96)

[Pereira and Plosker, Conjecture 1](https://arxiv.org/pdf/1405.2845#page=7)
ask about a generalized Dirichlet series $Z$ absolutely convergent
on $`\Re s\ge1`$ with a simple zero at 1. Does positivity for real
$`s>1`$ characterize the existence of a nonzero positive-coefficient
series $B$ with the same convergence such that
```math
 \frac{Z(s)B(s)}{s(s-1)}
```
is completely monotone on $`(1,\infty)`$?

**The answer depends on the meaning of a simple zero at the boundary.**
The source leaves that convention unspecified.

- **No** for a nonzero derivative from the closed half-plane. There are
  [counterexamples](counterexample.md) even with uniform convergence
  of the derivative series, built from two probability vectors.
- **Yes** for a simple zero of a holomorphic extension through 1.
  A [Dini bound](dini.md) on the boundary derivative already suffices.
  This threshold is sharp among concave moduli of continuity.

## The exact test

For $`Z(s)=\sum a_j e^{-\lambda_js}`$ with $`Z(1)=0`$ and finite
right derivative, a multiplier exists if and only if
```math
 Z(s)>0\ (s>1),\qquad Z'(1+)>0,\qquad
 \int_0^\infty \left|\sum_{\lambda_j\le t}a_j e^{-\lambda_j}\right|dt
 \lt\infty .
```
The [proof](PROOF.md) constructs $`B(s)=\sum_i c_i^s`$ with $c$
a probability vector. The extra step is to make all multiplicities
integers while preserving infinitely many inequalities.

## Exact catalytic majorization

Write $`x\prec y`$ when the sorted partial sums of $x$ are bounded
above by those of $y$ and their totals agree. A catalyst is a
probability vector $c$ for which $`x\otimes c\prec y\otimes c`$,
where the tensor product lists all pairwise products.

For finite or countably supported probability vectors $x,y$ of
finite entropy with distinct multisets of positive entries, an
exact finite or countable catalyst exists precisely when
```math
 H(x)>H(y),\qquad
 \sum_i x_i^s\lt\sum_i y_i^s\quad\text{for all real }s>1 .
```
Here $`H(v)=\sum_{v_i>0}v_i\log(1/v_i)`$. The integral condition is
automatic for these inputs. [Further criteria](catalysts.md) determine
when $c$ can have finite entropy or a finite power sum at a prescribed
order between zero and one. In particular, some finite-entropy input
pairs admit catalysts but force every catalyst to have infinite entropy.

**Approximate return of the catalyst.** [Lin Tao](https://hexagonmath.org/pdf/2612.04164v1#page=1) considers positive vectors with equality at a single finite order $`q>1`$. For a quadratic contact, the preprint gives an optimal return error of order $`D^{-(q-1)/q}(\log D)^{1/q}`$ in total variation at dimension at most $D$. The output system must still be exact. Equality at $q$ violates a strict inequality in the exact-return criterion above, so allowing the catalyst to change matters.

**Scope and checks.** Complete proposed written proofs for both specified
conventions. No assertion about the authors' intended convention, or a
general characterization when the right derivative fails to exist
finitely. The [source audit](audit.md) credits the prior repository
argument and records a priority limit on the general positive
convolution method. [Finite exact checks](check.py) supplement the
proofs. No independent review of the new arguments or external
refereeing.

**Lean status:** partial. [`PereiraPloskerTrumping.lean`](../../lean/Conjectures/PereiraPloskerTrumping.lean)
and its submodules prove the multiplier and catalyst criteria, the
counterexamples and the Dini and holomorphic cases, with only the
standard axioms and no assumed theorem. The [catalyst entropy
note](catalysts.md) now has a partial formalization. See the
[formalization scope](FORMALIZATION.md). An [external Lean proof](#external-lean-proof-of-the-mission-goal)
outside the shared package proves the criterion for a catalyst of finite
entropy in §1 of that note. Its statement does not include the pair whose
catalysts all have infinite entropy or the power-sum criterion in §2.

## External Lean proof of the mission goal

[When does a countable catalyst have finite Shannon entropy?](../../integrations/prove2me/missions/pereira-plosker-trumping/goal.lean) · [Lean proof](../../integrations/mission-proofs/criterion.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This proves the criterion in §1 of the [catalyst entropy note](catalysts.md). Let $`x,y`$ be probability vectors of finite entropy with $`H(x)>H(y)`$ and $`\sum x_i^s\lt\sum y_i^s`$ for all real $`s>1`$. A catalyst of finite entropy exists if and only if $`\int_0^\infty t\,U(t)_-\,dt\lt\infty`$, where $`U(t)=\sum_{y_i\ge e^{-t}}y_i-\sum_{x_i\ge e^{-t}}x_i`$ and $`a_-=\max(0,-a)`$. Vectors are indexed by the natural numbers, with zeros allowed. Majorization is stated as $`\sum(x_ic_j-p)_+\le\sum(y_ic_j-p)_+`$ for all $`p\ge0`$. The shared theorems `countable_catalyst_iff` and `exists_catalyst` say nothing about the entropy of the catalyst. The pair whose catalysts all have infinite entropy and the power-sum criterion in §2 are not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
