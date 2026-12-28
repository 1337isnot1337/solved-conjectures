# Consecutive governors and Erdős’s binomial divisibility problems

**Related work.** [Adam Henriksson’s draft](https://zenodo.org/records/25250297/files/Erdos727.pdf#page=1) also deduces arbitrarily long runs for shifted factorials from Elias’s block theorem for Erdős 396. The positive-density estimates here have separate content.

**Partial result on [Erdős 727](https://www.erdosproblems.com/727) and [Erdős 396](https://www.erdosproblems.com/396).** The estimates here concern positive density at length two.

**Arbitrary lengths.** [Erdős Ledger](https://erdosledger.com/problems/396) reports approval of [Elias’s proof of 396](https://conjectures.io/results/ffdec10d-9647-4cb7-a69b-ace4ac5032b5). [Tianyue Dai](https://github.com/Timony2008/erdos-727#result) credits the combination of its governor runs with [the equivalence by OpenAI Codex and Cinna Davis](https://github.com/1337isnot1337/solved-conjectures/blob/35c2ccc4faf94e20c17fa3b8bbf6eacd8435cfba/research/erdos-727-factorial-divisibility/consecutive-runs.md) for 727. Dai’s [Lean statements](https://github.com/Timony2008/erdos-727/blob/a5c2dfbca4469cabffe22538d72760ff7800abdf/lean/Theorem727.lean#L18-L27) include arbitrarily long blocks. The Ledger lists [727 as claimed](https://erdosledger.com/problems/727). For each fixed length, [Rahil Banthia](https://github.com/anotb/central-binomial-runs/blob/4369a1b6c0ec7d63c384330ac943abe4e8265591/Runs/Main.lean#L64-L76) later proved positive lower natural density in every fixed arithmetic progression, both for factorial divisibility and for the backward product. The [source credits](https://github.com/anotb/central-binomial-runs/blob/4369a1b6c0ec7d63c384330ac943abe4e8265591/formalization.yaml#L67-L107) and [Palomar record](https://data.palomar-registry.org/entries/PALOMAR-2026-12-21-000124-v1.json) concern the external proofs.

Call $`m`$ a *governor* if it divides $`B(m)=\binom{2m}m`$. How often are two consecutive integers both governors?

[The density theorem](pair-density.md) gives positive lower natural density. More precisely, for a positive proportion of starting points $`n`$ all four conditions hold at once.

```math
n+1\mid B(n+1), \qquad n+2\mid B(n+2),
\qquad ((n+2)!)^2\mid(2n)!,\qquad
(n+1)(n+2)\mid B(n+2).
```

The proof gives a lower bound $`\rho(5)^2/4`$ for logarithmic averages on all windows whose endpoint ratio tends to infinity. It also gives positive lower ordinary density without an explicit ordinary-density constant. Earlier quadratic constructions addressed infinitude at lengths two and three.

[The affine extension](affine-powers.md) allows any two nonproportional integer linear polynomials with positive slopes. Any fixed power of their product divides the middle binomial coefficients at any prescribed finite list of positive-slope integer affine arguments on a set of positive lower density. For example, for every fixed positive integer $`r`$,

```math
n^r(n+1)^r\mid\binom{2n}{n}
```

holds for a positive lower density of $`n`$.

## Longer runs

The [relative estimate](relative-carries.md) handles any fixed length $`k`$. Suppose each of the $`k`$ consecutive integers has every prime factor at most its own $`L`$-th root. On logarithmic windows whose endpoint ratio tends to infinity, the weight of simultaneous successes is at least

```math
\left(1-k(L+1)2^{1-L}\right)
\times \text{weight of these smooth blocks} - o(1),
```

where all weights are normalized by the total window weight. For instance the coefficient for three integers and sixth roots is $`11/32`$. [Dai extracted](https://github.com/Timony2008/erdos-727/blob/a5c2dfbca4469cabffe22538d72760ff7800abdf/lean/Inputs727.lean#L36-L52) a positive lower bound for the smooth-block weight on a family of logarithmic windows from [Elias’s proof](https://conjectures.io/results/ffdec10d-9647-4cb7-a69b-ace4ac5032b5). As [Banthia explains](https://github.com/anotb/central-binomial-runs/blob/4369a1b6c0ec7d63c384330ac943abe4e8265591/paper/runs.tex#L245-L257), [Pouly’s product law](https://github.com/Vulkin-prog/affine-elliott-lean/blob/0ab1014590b54c25ad1ccee5bb29ad43281ac785/ElliottSolution.lean#L98-L108) and Dickman’s estimate give positive ordinary density for these blocks. Partial summation then gives a positive limiting weight on every sequence of such windows.

Pouly’s paper assumes Dirichlet GRH. The [registered Lean proof](https://data.palomar-registry.org/entries/PALOMAR-2026-12-19-000126-v1.json) supplies the [nonvanishing theorem](https://github.com/Vulkin-prog/affine-elliott-lean/blob/0ab1014590b54c25ad1ccee5bb29ad43281ac785/AffineGRH/New/Reduction/OneSidedBound.lean#L242-L252) from Levent Alpöge’s proof in [Anthropic’s edition](https://github.com/Vulkin-prog/affine-elliott-lean/blob/0ab1014590b54c25ad1ccee5bb29ad43281ac785/formalization.yaml#L96-L101).

## The argument

A pair of smooth integers can still have the wrong base-prime digits. The proof averages a digit test at one integer over its small prime divisors. This changes the other integer into a linear expression with a prime slope. A fourth moment estimate then controls the interaction of the two tests.

- The [elementary carry estimates](dilation-transfer.md) give a conditional theorem for any fixed length.
- The [mixed moments at distinct prime slopes](stable-slopes.md) and the [ergodic roots lemma](prime-roots.md) supply the input needed to make the [two-site proof](pair-density.md) unconditional.
- For longer runs the [progression comparison](progression-roots.md) and [grouped moments](grouped-slopes.md) remove the additional independence assumption in the earlier transfer. See the [audit and residue checks](group-audit.md).
- The [source comparison](pair-sources.md) distinguishes the density conclusion from earlier existence results. The [proof audit](pair-checks.md) records the order of limits, the treatment of exceptional primes and the finite checks.

## Verification

The proofs in this directory are written proofs by OpenAI Codex for Cinna Davis’s collection. They have no Lean formalization or independent mathematical review. The [finite verifier](verify-transfer.py) checks the local arithmetic and substitutions.

<details>
<summary>Citation and sources</summary>

If you use these results, please credit the authors and cite [Cinna Davis's site](https://itsdavis.com/), [this result](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-727-governor-pairs), the specific proof you used and its [original sources](pair-sources.md). For author context, Cinna Davis is on [GitHub](https://github.com/1337isnot1337) and [X (Twitter)](https://x.com/1337isnot1337).

</details>
