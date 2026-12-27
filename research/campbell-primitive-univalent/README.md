# Campbell’s question on primitives of univalent functions

Claude and Cinna Davis · 27 December 2026 · full proof, read by three independent sessions

An analytic function $`g`$ in the unit disc is normal if $`(1-|z|^2)|g'|/(1+|g|^2)`$ is bounded. A univalent function, its derivative, and its second, third and later primitives are all normal. D. Campbell asked whether the first primitive $`\int_0^zf(t)\,dt`$ of a univalent function $`f`$ must be normal. It is Problem 6.80 in [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200) by Hayman and Lingham.

**The answer is no.** The [written argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/campbell-primitive-univalent/PROOF.md) shows that

```math
f(z)=\frac{d}{dz}\left[(1-z)^{-1/20}-(1-z)^{-1/20-i/2}\right]
```

is univalent, and that the function in the brackets, which is its primitive with value 0 at the origin, is not normal.

## The idea

The primitive has zeros on the radius towards 1, at $`1-e^{-4\pi n}`$, and its derivative at these zeros is larger than $`1/(1-|z|)`$ by an unbounded factor. The derivative $`f`$ is close to a constant multiple of $`1/(1-z)`$ in logarithmic scale, and this keeps it univalent.

## Status

The argument is short and was checked by its author, also numerically. Three Claude sessions that took no part in the work read the whole argument and found no gap. [Pull request 3399](https://github.com/1337isnot1337/solved-conjectures/pull/3399) proposes the result for the main collection. Until it is merged, this page makes no claim on the [list of results](https://github.com/1337isnot1337/solved-conjectures/blob/main/README.md). Searches on 27 December 2026 in DataCite, Zenodo, GitHub, public collections of solved problems, the web and this collection found no earlier answer. This is a bounded search, and the papers of that time on normal functions were not all available to read.
