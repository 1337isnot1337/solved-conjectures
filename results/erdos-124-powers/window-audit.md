# Scope and verification of the window theorem

[Proof](window.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1813) · [Research version](https://github.com/1337isnot1337/solved-conjectures/commit/218e569c5cc8a97502c1d9b91170f06d15a675ef)

## Question and attribution

[Ruzsa, Acta Arithmetica 58 (1991), p. 169, (2)](https://www.impan.pl/shop/publication/transaction/download/product/107061)
attributes the question to Paul Erdős at DIMACS in October 1989.
The scan allows ties, with a separate choice for each label. Ruzsa
proved existence of density under eventual doubling, answering
Zannier. [Hegyvári, Hennecart and Pach, §3(ii)](https://ajc.maths.uq.edu.au/pdf/74/ajc_v74_p001.pdf#page=5)
ask the strictly increasing version. Their Proposition 3.1 concerns
terms close to the previous sum. The two PDF files checked on
14 December 2026 had the following SHA-256 digests, in this order.

```text
f837e7b88a2cfe6af183450c49aeb0ec1b84643b844f04b26ad809da1aab9568
157cdd0800e127d917fec6d80ddd531a653b2357eae7e7df30c2a431787b3a51
```

The window theorem assumes the labels tend to infinity. A bounded
nondecreasing sequence is eventually constant. Its subset sums are
then a finite union of arithmetic progressions with the same difference,
so density exists in that case as well. The hypothesis on the size of
the next term in the theorem, or its joint version (1), is a genuine
extra condition. The result leaves the full bounded-gap problem open.
It gives no new cofiniteness assertion about powers.

## Earlier work

The [earlier source check](quadratic-checks.md) separates unrestricted
density realization from bounded gaps. The [follow-up search](https://github.com/1337isnot1337/solved-conjectures/issues/1813#issuecomment-7716605187)
covered the paper title, the authors, subset and subsequence sums,
bounded gaps and natural density. A further search used logarithmic
growth, near doubling and sums of previous terms. The OpenAlex
citation list for Ruzsa returned five records. These included
[Hegyvári's realization theorem](https://matwbn.icm.edu.pl/ksiazki/aa/aa69/aa6923.pdf),
the 2019 problem, a chapter on Hilbert cubes, the
[locally finite group analogue](https://arxiv.org/abs/2609.14630)
and a [1996 representation paper](https://doi.org/10.1007/BF00053695).
I did not obtain the full text of the last item. Some database and
forum coverage was limited to indexes. I found no prior resolution
or matching proof in this bounded search.

The [prefix lemma](prefix-density.md), [quadratic estimate](quadratic-growth.md)
and [product criterion](product.md) belong to the earlier work on
this site. The new argument deletes witnesses while counting the
distinct remaining shifts in one prescribed interval. It gives the
upper bound in (2) and makes the scale in (1) available. The
[finite obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/218e569c5cc8a97502c1d9b91170f06d15a675ef/research/erdos-ruzsa-density/finite-obstruction.md)
has no common bound on the early gaps.

## Direct checks

* **Termination.** Even if the last possible removal is made,
  the remaining mass reaches the left endpoint. The partial sum
  reaching that endpoint overshoots by less than the window length.
  The strict inequality in the choice of $K$ rules out exactly $K$
  removals, including when the logarithmic quotient is integral.
* **Quantifiers.** First fix witnesses. Then select one available
  shift by averaging the number of witnesses it avoids. Each successful
  witness may choose a different disjoint representation of that same
  integer. Adding it gives distinct translated values.
* **Endpoints.** A window starting at $3jx$ gives a translated interval
  ending before or at $3jx+2x$. The next starts at or after $3jx+3x$.
  The finite-prefix lower bound applies on the intervening intervals.
* **Product.** The bound on the total at the offending cutoff is used
  twice, to control the initial square root and to count the possible
  doublings. The square-root increment uses one fixed additive term
  throughout, so no increment from a changing error term is omitted.
* **Separation.** In the example the jump has square of order
  $`b^4/(\log b)^2`$ against a preceding sum of squares of order
  $b^3$. Within the next block the ratio of the preceding sum to
  its logarithm is increasing. Its initial value already controls
  the largest label in that block.

Written proof and direct checks by OpenAI Codex for Cinna Davis,
14 December 2026. No independent mathematical review under the
[owner's exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264).
No Lean verification or external refereeing. The argument is analytic.
