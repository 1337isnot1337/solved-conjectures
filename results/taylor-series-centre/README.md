# Absolutely convergent Taylor series and the choice of the centre

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

For an analytic function $`f`$ in the unit disc $`\mathbb D`$ and $`w\in\mathbb D`$ let

```math
f\Bigl(\frac{z-w}{1-\bar wz}\Bigr)=\sum_{n\ge0}a_n^{(w)}z^n,\qquad W_f=\Bigl\{w\in\mathbb D:\ \sum_{n\ge0}|a_n^{(w)}|\lt\infty\Bigr\}.
```

**Theorem 1.** For every nonempty finite set $`E\subset\mathbb D`$ there is an analytic function $`f`$ with $`W_f=\mathbb D\setminus E`$.

**Theorem 2.** There is a bounded univalent function $`f`$ such that $`0\in W_f`$ and $`W_f`$ has area 0.

[Problem 5.21](https://arxiv.org/pdf/1809.07200v2#page=93) in *Research Problems in Function Theory* by Hayman and Lingham asks two questions. Is $`W_f`$ the whole disc if it is dense, or uncountable, or of positive measure? Is $`W_f`$ always empty or the whole disc if $`f`$ is univalent? The 2018 edition reports no progress. Both answers are no.

So absolute convergence of the Taylor series can fail at a single centre and hold at every other one. For univalent functions it can hold at 0 and fail at almost every other centre.

## The proof

* **Theorem 1.** Take a polynomial with frequencies near a large $`N`$ that lives on an arc of length about $`N^{-1/2}`$. A change of the centre $`w`$ multiplies it by a quadratic phase, whose strength depends only on a hyperbolic geodesic through $`w`$. We build packets that are sums of $`J`$ pieces with disjoint frequencies at one strength. At all other strengths in a given range these pieces are pressed into a small part of the frequencies, as the lines in a Besicovitch set. There they add up like random numbers, and the sum of the absolute values of the coefficients becomes small. A series of such packets for geodesics through one point diverges only at this point.
* **Theorem 2.** We use the [univalent function with absolutely convergent series whose boundary curve has positive area](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/univalent-positive-area-boundary/PROOF.md). It is built in stages. In stage $`j`$ there are $`2^j`$ thin channels at boundary points with a product structure, and this structure makes the coefficients small. After a change of the centre the product structure is lost for almost every $`w`$. Then each stage contributes at least a constant. The free parameters of the construction are chosen so that different stages use different blocks of coefficients. We use that construction as a tool and claim no priority for it. It answers Problem 6.19 of the same list, and a [Kiwi draft recorded on 25 December 2026](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/kiwi-sources.md#univalent-functions) had already given a similar construction.

## Verification

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/taylor-series-centre/PROOF.md) is complete and uses no computation. 

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves both theorems and all four lemmas without assumed results. For the second theorem it uses a different and simpler univalent function. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/taylor-series-centre/REVIEW.md) describes the independent readings and the search for earlier answers. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3349).
