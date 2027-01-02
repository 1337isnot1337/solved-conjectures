# Shapiro’s separated generators

**Partial result for [Erdős 951](https://www.erdosproblems.com/951).** Suppose products of distinct finite nonnegative exponent vectors in an increasing sequence of real generators above one are at least one apart. Must the generator count eventually be at most the prime count $`\pi(X)`$? The question for arbitrary reals remains open.

**Beurling’s counting condition.** Let $`N(x)`$ count products up to $`x`$ by exponent vector. [Pavlenkov’s November manuscript](https://arxiv.org/abs/2611.37453v1) and [the December revision with Zorin, Theorem 2.1](https://arxiv.org/pdf/2611.37453v2#page=3) give a nonclassical system with $`N(x)=x+o(\log x)`$. By [Theorem 2.3 of the revision](https://arxiv.org/pdf/2611.37453v2#page=4), such a system has generator count at most $`\pi(x)`$ for arbitrarily large $`x`$. Shapiro asks for the comparison at **all** sufficiently large $`x`$ under unit separation. Yi Yu treats [finite deletions with at most one adjunction](https://zenodo.org/records/24739876/files/ext_erdosproblems_951_beurling_sc.pdf#page=1) and [all finite modifications](https://zenodo.org/records/24767570/files/ext_erdosproblems_951_beurling_sc_ext1.pdf#page=2) of the ordinary primes for Beurling’s question.

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves the separation of products in the signed construction, Schinzel’s inequality for units, the bounds for quadratic fields and the numerical constants. The uniform theorem below is only reduced to three unproved claims of its written proof, which are explicit hypotheses.

## A common cutoff for all totally real fields

Consider algebraic integers in one totally real field of degree at least two, with the absolute values in every other embedding at most one. The field and the family can change with $`X`$. Above a cutoff depending only on $`\epsilon>0`$, only finitely many fields can supply $`\epsilon\pi(X)`$ multiplicatively independent generators. The golden-ratio field uniquely maximizes the count at all sufficiently large cutoffs.

For $`\phi=(1+\sqrt 5)/2`$ the sharp leading coefficients relative to $`\pi(X)`$ are

- $`(1-\phi^{-2})/(2\log\phi)`$, about 0.642, with positive conjugates and separation.
- $`(1-\phi^{-1})/\log\phi`$, about 0.794, allowing both signs and requiring only independence.

With both signs **and** separation, one infinite sequence gives coefficient $`\sqrt{\phi/2}(1-\phi^{-1})/\log\phi`$, about 0.714. Its generators are prime elements selected so that their two potentially dangerous translates are divisible by omitted prime ideals. The sharp signed coefficient with separation is unknown.

## Proofs and checks

[Uniform theorem](UNIFORM.md) · [Signed construction](SIGNED.md) · [Source and proof audit](UNIFORM-AUDIT.md) · [Earlier ordinary-prime and fixed-field results](../../docs/shapiro-research.md)

The arguments are author-checked written proofs. There has been no independent review or external refereeing. Run `python3 results/erdos-951-shapiro/check_uniform.py` for the [finite arithmetic checks](check_uniform.py).
