# A bounded analytic function with an unbranched level curve of infinite length

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

**Theorem.** There are a bounded analytic function $`f`$ in the unit disc $`\mathbb D`$ and a number $`c>0`$ with these properties. The set $`\{|f|=c\}`$ contains no zero of $`f'`$. One of its components has infinite length. This component is a simple analytic curve, and both its ends converge to the same point of the unit circle.

In 1982 [Barth and Clunie](https://doi.org/10.1090/S0002-9939-1982-0660605-9) constructed a bounded analytic function that has a level set component of infinite length. Their component is highly branched. They asked whether an unbranched one is possible. This is [Problem 5.70](https://arxiv.org/pdf/1809.07200v2#page=112) in *Research Problems in Function Theory* by Hayman and Lingham, and the 2018 edition reports no progress. The answer is yes.

## The proof

* **One curve.** Let $`N`$ be a component of $`\{|f|<c\}`$ whose closure meets the circle in only one point. The maximum principle shows that the boundary of $`N`$ inside the disc is a single curve.
* **Many excursions.** On short arcs near this point the boundary values of $`\log|f/c|`$ jump between a large positive and a small negative number. The mean over each period stays the same. The curve then has to go around each positive piece, up to a height comparable to the period. This adds a fixed multiple of the length of the arc. Because the means are kept, the step can be repeated on finer and finer scales, as often as we like.
* **Keeping away from the circle.** At the end we make $`|f|>c`$ on the whole circle except at the one point. Zeros of $`f`$ very close to the circle compensate for this, so that $`f`$ hardly changes inside.
* **No branch points.** The construction leaves one free parameter. By Sard's theorem almost every value of it gives a level set without critical points.

## Verification

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/unbranched-level-curve/PROOF.md) is complete and uses no computation. There is no Lean formalization. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/unbranched-level-curve/REVIEW.md) describes the independent readings and the search for earlier answers. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3404).
