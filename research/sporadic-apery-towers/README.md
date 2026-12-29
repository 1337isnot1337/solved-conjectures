# The fifteen sporadic Apéry-like sequences

**Tower formulas in a separate preprint, checked 29 December 2026.** [Joshua Crisafi’s preprint](https://hexagonmath.org/pdf/2612.11295v1#page=4) also addresses Blanco Gómez’s tower conjecture for all fifteen sequences. [Corollary 7.12 and Proposition 7.13](https://hexagonmath.org/pdf/2612.11295v1#page=41) give the two-series formula starting at $`r=0`$ for the twelve symmetric rows and the three Cooper rows respectively. They control convergence uniformly in the initial index, with the Cooper case continuing on [p. 42](https://hexagonmath.org/pdf/2612.11295v1#page=42).

The [prime table](https://hexagonmath.org/pdf/2612.11295v1#page=7) and [Definition 2.1](https://hexagonmath.org/pdf/2612.11295v1#page=8) cover all fifteen rows for every prime $`p\ge11`$. For example, the hypotheses exclude $`p=7`$ for $`s_7`$ and $`p=5`$ for $`D`$ and $`s_{10}`$. The drafts here include those cases. Compare the explicit prime ranges before using either argument. This is a comparison of statements, with no claim of priority or independent proof verification.

**Transfers for two rows.** [Santiago Pineda Montoya and Vedran Menđušić](https://hexagonmath.org/pdf/2612.08950v1#page=1) treat Liu’s fourth-order congruences for $`\delta`$ and $`\zeta`$ at all primes $`p\ge5`$. Their results also control how fast successive differences normalized by $`p^{3r}`$ approach a limit. Those estimates refine the comparison of adjacent levels for these two rows.

**Cooper’s exceptional primes, checked 29 December 2026.** For the original sequence $`s_{18}`$ (A183205), [Zixuan He, Theorem 1](https://worldresearchstate.com/research/papers/WRS-P000555/v/1/paper.pdf#page=3) gives divisibility of $`s_{18}(m2^r)-s_{18}(m2^{r-1})`$ by $`2^{2r+3}`$ for $`m\ge2`$ and $`r\ge1`$. [Theorem 2](https://worldresearchstate.com/research/papers/WRS-P000555/v/1/paper.pdf#page=4) gives the corresponding modulus $`3^{3r-1}`$ for $`m\ge3`$ and $`r\ge1`$, strengthened to $`27`$ for $`r=1`$. The signed interpolation draft below assumes $`p\ge5`$ for this sequence. The [public GitHub copy](https://github.com/eli3360593302-hue/published-preprints/blob/8b0ec052eb00fdab3c2ae03b62bbc852f3606e13/papers/g2-4558/v1.0/Exceptional-prime%20towers%20for%20the%20level-eighteen%20sporadic%20sequence.pdf) is present in the push of 1 December 2026 at 15:19:10 UTC (GitHub event 28890435445).

**External contribution for mathematical review on research.** Farzeen Ilyas Zargar
([@farilyaz](https://github.com/farilyaz)), with AI assistance.
Adapted from [MathProofs at 07600ed](https://github.com/farilyaz/MathProofs/blob/07600ed6035d86ac04d043bdd81d83029eed8ea0/catalog/SPORADIC_TOWERS.md)
under the [MIT license](LICENSE).

**Proposed resolution under review.** Eight cases have arguments in
Roberto Blanco Gómez’s preprints. Seven further arguments are drafts in
this repository. Taken together they would establish the interpolation
conjecture for all fifteen sequences for every prime $`p\ge7`$. At $`p=5`$ the arguments cover fourteen cases.
For η the [exceptional prime draft](almkvist-eta/EXCEPTION.md)
rules out any analytic germ even on an infinite subsequence at five.
The earlier [nine-point test](almkvist-eta/FIVE.md) only
excludes a single series with integral coefficients.
The numerical checks do not establish this conclusion by themselves.

## What the conjecture asks

In the [original paper](https://doi.org/10.5281/zenodo.23935071), see
the conjecture following the numerical tests in the section on the other
nine sporadic sequences. For each sequence $`u`$, for all but finitely
many primes $`p`$, the aim is to find a character $`\chi`$ and, for each
positive integer $`m`$, two $`p`$-adic power series such that

```math
u(mp^r)=\Phi_m(p^r)+\chi(p)^r\Psi_m(p^r)\qquad(r\ge0).
```

Both series must converge on a disc of radius greater than one with
bounds uniform in $`m`$. A single series means $`\Psi_m=0`$.
The radius and bound can depend on the prime and sequence. At a fixed
prime the minimum radius and maximum bound across fifteen cases suffice.

## Existing preprints by Blanco Gómez

| Cases | Where to check the argument |
| --- | --- |
| $`A`$ (Franel), $`C`$, $`\alpha`$ (Domb), $`\gamma`$ (Apéry), $`\delta`$, $`\varepsilon`$ | [Six-case theorem](https://aixiv.online/abs/2611.01460) with the [earlier three cases](https://aixiv.online/abs/2611.01461). |
| $`E`$ | [Balanced digits](https://aixiv.online/abs/2611.01459) and the [seven-case integral result](https://aixiv.online/abs/2611.01458). |
| $`\zeta`$ | [Two-variable Frobenius structure](https://aixiv.online/abs/2611.01457), Theorem A. In the [source package](https://doi.org/10.5281/zenodo.24089765), see the proof using the integral vector $`\beta(m)`$ and the fixed matrix $`G^\natural(mz)`$. These give uniform bounds since $`\lvert m\rvert_p\le1`$. The negative part vanishes for $`p\equiv1\pmod6`$, so the character modulo three works. |

## How to read the seven arguments

The target concerns the entire tower, including level zero. Checking
arbitrarily many individual congruences would still leave convergence
on a larger disc and the uniform bound in the multiplier to prove.

Read B before F for the digit decomposition. For the Cooper cases,
start with the unit products in s₇, then the split into two ranges in
s₁₈, and finally the four thresholds in η. The separate argument at
five uses the same unit products but studies the radius of the forced
asymptotic series. The conjecture permits exceptional primes.

## Seven proof drafts

The character modulo three is positive at 1 and negative at 2.
The quadratic character modulo five is positive at 1 and 4 and negative
at 2 and 3. The prime column gives the range claimed in each draft.

| Case | Primes | Interpolation | Step to scrutinize |
| --- | --- | --- | --- |
| [Zagier B](zagier-b/README.md) | $`p\ge5`$ | Modulo three | Reflection of the fractional products in Section 4. |
| [Zagier D](apery-zeta-two/README.md) | $`p\ge3`$ | Single | Sum of the rational residues over all digits. |
| [Zagier F](zagier-f/README.md) | $`p\ge5`$ | Modulo three | Exterior determinant in Section 3 and comparison with C in Section 7. |
| [Cooper s₇](cooper-s7/README.md) | $`p\ge5`$ | Single | Boundary term at odd indices and divisibility at $`y=-1`$. |
| [Cooper s₁₀](fourth-powers/README.md) | $`p\ge3`$ | Single | Cancellation at all fractional parameters $`j/4`$. |
| [Cooper s₁₈](cooper-s18/README.md) | $`p\ge5`$ | Modulo three | Rank of the residue at $`y=-1/4`$ and the analytic inverse. |
| [Almkvist–Zudilin η](almkvist-eta/README.md) | $`p\ge7`$ | Modulo five | Two simultaneous intersections at $`y=-2/3`$ and the determinant in Section 4. |

The signed formulas allow a zero second series. The drafts give separate
arguments that a single series cannot suffice for $`B(5^r)`$, $`F(5^r)`$,
$`s_{18}(11^r)`$, $`\eta(7^r)`$ and $`\eta(13^r)`$. Those arguments use the
coefficient bounds as well as the finite calculations. For η there is
also an [explicit formula for the alternating cubic](almkvist-eta/README.md#5-detecting-the-alternating-term).

## Reproduce the finite checks

From the repository root with Python 3.10+ and [uv](https://github.com/astral-sh/uv) run

```sh
uv run --no-project --with sympy==1.14.0 --with mpmath==1.3.0 python -B research/sporadic-apery-towers/check_sporadic.py
```

With SymPy installed use
`python3 -B research/sporadic-apery-towers/check_sporadic.py`. The [runner](check_sporadic.py)
executes 13 scripts and stops on a failed check. The symbolic checks for
[s₁₈](cooper-s18/check_reduction.py) and
[η](almkvist-eta/check_reduction.py) retain the level
as an indeterminate. They verify the algebra used in the reduction.
The remaining steps include convergence, residue identities and
passage to infinite products. None of the seven proofs is Lean-certified.

For review, give the sequence, section, exact equation and the first
step you cannot justify. Include a theorem number and a link if you
know a prior resolution. The case list describes scope and attribution,
without a claim of priority.

## Review record

The [source workflow](https://github.com/farilyaz/MathProofs/actions/runs/50737915969)
ran these thirteen scripts at the pinned revision. The individual
scripts are unchanged. The runner locates the case folders beside it.
The computations check finite identities and examples. Independent
review of the analytic arguments and priority is outstanding.

The bounded search used the author's name, the source DOI, the aiXiv
identifier 2611.01460 and the terms “sporadic Apéry”, “interpolation”
and “Almkvist–Zudilin”. I checked both upstream branches
(`28d7851d7` and `8719546c2`), issues and pull requests, GitHub code,
DataCite, OpenAlex citations, Hexagon and Palomar. OpenAlex returned
the E, seven-case and ζ papers above and a
[paper on two cellular integrals](https://doi.org/10.5281/zenodo.24135489).
The [Gessel–Lucas computation](https://doi.org/10.5281/zenodo.25034836)
concerns congruences. I found no indexed proof of the precise seven
tower assertions in this search. Semantic Scholar did not resolve the
source DOI. This is a partial literature check and makes no claim of
priority. Please supply any earlier theorem implying these assertions.
