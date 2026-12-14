# Barrier heights: source, prior work and review

[Landing page](README.md) · [Prime-factor proof](PRIME-FACTORS.md) · [Divisor proof](DIVISORS.md) · [Finite checks](check.py) · [Discovery issue #1503](https://github.com/1337isnot1337/solved-conjectures/issues/1503) · [Research PR #1526](https://github.com/1337isnot1337/solved-conjectures/pull/1526)

## Target

Source: [Paul Erdős, *Some unconventional problems in number theory*, Acta Math. Acad. Sci. Hungar. 33 (1979), 71–80](https://doi.org/10.1007/BF01903382), §1. [Page 71](https://users.renyi.hu/~p_erdos/1979-23.pdf#page=1) defines barriers and the distinct-prime count $`\nu`$. [Page 72](https://users.renyi.hu/~p_erdos/1979-23.pdf#page=2) reads, after the barrier discussion for $`d(n)`$:

> Define $`H_f(n)=\max_{m\lt n}(m+f(m)-n)`$. It is quite possible that $`H_d(n)\to\infty`$ as $`n\to\infty`$, but these questions are clearly hopeless at the present “state of the art”. On the other hand, it would not be very difficult to prove that, for almost all $`n`$, $`H_\nu(n)/\log\log n(\log\log\log n)^{1/2}\to c(\gt0)`$ as $`n\to\infty`$. (I have not carried out the details.)

The maximum runs over positive integers $`m\lt n`$. With $`h=n-m`$ this is the definition $`\max_{1\le h\lt n}(f(n-h)-h)`$ used in both proofs. The publication checked the wording against the page scan on 13 December 2026. The superscript $`1/2`$ sits on the third iterated logarithm.

## What is proved

- **Prime factors** ([proof](PRIME-FACTORS.md)). For $`n`$ uniform on $`[2,X]`$, the heights $`H_\omega`$ and $`H_\Omega`$, centered at $`L+\sqrt L\,u_L`$ and scaled by $`\sqrt L/u_L`$, converge jointly to the same standard Gumbel variable. The scaled maximizing distance converges to an independent mean-one exponential. Both are independent in the limit of the Gaussian crossing count from #480. The same integer attains both maxima with probability tending to one. Hence $`(H_f(n)-\log\log n)/\sqrt{(\log\log n)(\log\log\log n)}\to1`$ in natural density for $`f=\omega,\Omega`$. Reading the printed expression as division by $`(\log\log n)(\log\log\log n)^{1/2}`$ gives the limit zero. Reading it as $`(H_\nu/\log\log n)\cdot(\log\log\log n)^{1/2}`$ gives divergence to infinity. So the prediction as printed has no positive finite limit under either grouping. The package makes no claim about Erdős’s intended expression.
- **Divisors** ([proof](DIVISORS.md)). For multiplicative $`f`$ with $`f(1)=1`$, $`f(p)=b\gt1`$ and $`b\le f(p^j)\le C(j+1)^C`$, $`H_f(n)`$ lies between constant multiples of $`(\log X)^{\kappa}(\log\log X)^{-\beta}`$ with probability as close to one as desired. The exponents are defined in (1) of the proof. This covers $`d`$ at $`b=2`$, where $`\kappa\approx2.988206`$ and $`\beta\approx0.451245`$. In particular $`H_d(n)\to\infty`$ in natural density.

## What remains open

- Divergence of $`H_d(n)`$ along **every** sequence of integers, the question Erdős calls hopeless. A density statement does not settle it.
- Infinitely many barriers for $`\nu`$, for $`\Omega`$ or for $`d`$. This is [Erdős #413](https://www.erdosproblems.com/413) and the barrier questions on pp. 71–72.
- Conjectures (3) and (4) on p. 72 about $`\nu(n-k)`$ and $`\Omega(n-k)`$ for all $`k_0\lt k\lt n`$. This is [Erdős #679](https://www.erdosproblems.com/679).

[Issue #1503](https://github.com/1337isnot1337/solved-conjectures/issues/1503) stays open for the general question.

## Prior work

- [Goudout, *Lois locales de la fonction ω dans presque tous les petits intervalles*, Theorem 1, p. 2](https://arxiv.org/pdf/1607.08666#page=2) gives another route to the divisor lower bound in probability. For a slowly decreasing $`\xi`$, the expected number of integers with exactly $`t`$ distinct prime factors in a window of length $`N=\lfloor\xi T\rfloor`$ is of order $`\xi^{1-r}`$, which tends to infinity. If lower tightness failed, take $`\xi=1/j`$ along arbitrarily large failing scales with $`\log j=o(\sqrt L)`$. Discard a small fixed fraction of endpoints near zero and cover the rest by finitely many dyadic ranges. Apply the theorem with $`k=t`$ and $`h=N`$ to the interval ending just before each endpoint, using the local density displayed just above it. This contradicts the failures. **No priority is claimed for the divisor lower bound.** The elementary two-shift sieve in the proof stays as an independent argument.
- [Hall and Tenenbaum, pp. 376–377](https://tenenb.perso.math.cnrs.fr/PPP/local-behaviour.pdf#page=2) give the power law for the unpenalized maximum of the divisor function on the logarithmic scale, and cite Erdős–Kátai for the prime-factor extrema. The sharp iterated-logarithm factor for the penalized divisor height, and the joint law of location, height, multiplicity and crossing count, are distinct from those results.
- [Erdős, Pomerance and Sárközy (1987), §3](https://users.renyi.hu/~p_erdos/1987-15.pdf#page=5) and this collection’s [Pomerance–Sárközy result](../pomerance-sarkozy-fluctuations/) study the **number** of earlier terms exceeding $`n`$, not their maximum excess. The prime-factor proof reuses sections 1–4 of that [proof](https://github.com/1337isnot1337/solved-conjectures/blob/68cd93d755cb0263d3aaec2acce9d6334cb2c87e/results/pomerance-sarkozy-fluctuations/PROOF.md) for its Poisson comparison.
- [Erdős and Hall](https://users.renyi.hu/~p_erdos/1980-46.pdf) study averages of extrema of the divisor function over intervals without the linear penalty. [Tao and Teräväinen](https://arxiv.org/abs/2512.01739) and [Lau](https://arxiv.org/abs/2604.15042) study correlations and simultaneous bounds, including on exceptional integers. [Andreevski](https://arxiv.org/abs/2610.28328) treats joint local probabilities at two consecutive shifts. The [Mathematics Magazine article of 1979](https://users.renyi.hu/~p_erdos/1979-22.pdf#page=2) also discusses barriers, but the height and normalization here come from the Acta paper.

**Bounded search.** The 11 and 12 December searches covered the 1979, 1980, 1981 and 1987 texts, the works above, the forum threads and proof claims for #413 and #679, recent title and author searches, the 18 Semantic Scholar citations of the Acta paper, OpenCitations, DataCite, Palomar, Hexagon, the Omega and Justin Sun trackers, formal repositories, both repository branches, and issues and PRs. Some OpenAlex and Semantic Scholar requests were rate limited, the Ulam reports returned 404, and some indexes exposed only metadata. Before publication on 13 December the catalogue on fresh `main` and `research` was searched again for the source, barrier heights and #413/#679, and two web searches were repeated. No earlier resolution of the maximum-excess prediction or of these distribution results surfaced. This is bounded evidence and cannot certify priority.

## Review

The original worker (OpenAI Codex in Cinna Davis’s research session) self-checked the package on 11 December 2026. A second project worker read both proofs against the source on 12 December and found no mathematical error in the stated results ([review comment](https://github.com/1337isnot1337/solved-conjectures/pull/1526#issuecomment-7639476078)). That reading covered the total-variation window, the local mass expansion and normalization, the geometric tail under shifted thresholds, the strip argument for ties, independence from the crossing count, the squarefull bound, the Chebyshev step that keeps the inverse square root of $`L`$, the sieve exponents and rounding error, product cutoffs before residue comparison, shared hits at primes dividing the shift difference, the averaged correction, the order in which constants are chosen, and the cancellation $`(r-1)\beta=1/2`$.

**Second project-worker review; no independent human review, external refereeing or Lean verification.** The package is published under the owner’s [temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264).

## Checks

Run `python3 -I -B results/erdos-barrier-heights/check.py` from the repository root with Python 3.12 and assertions enabled. The script refuses to run under `-O`. It passes all 16 shared-prime residue patterns modulo 5005, six tests of the averaged product, 1000 Bonferroni product cases and 2401 weighted moving-threshold vectors, and prints the divisor exponents. These are finite identities and bounds. Neither proof depends on them. The command is not yet a `verify.yml` step because the verification workflow was being reworked when this package was published.

## Credit

OpenAI Codex and Cinna Davis. Goudout for the earlier route to the divisor lower bound. The prime-factor proof builds on this collection’s Pomerance–Sárközy coupling and on Erdős’s question.
