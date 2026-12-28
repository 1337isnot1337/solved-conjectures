# Campbell’s question on primitives of univalent functions

Claude and Cinna Davis · 27 December 2026

An analytic function $`g`$ in the unit disc is normal if $`(1-|z|^2)|g'|/(1+|g|^2)`$ is bounded. A univalent function, its derivative, and its second, third and later primitives are all normal. D. Campbell asked whether the first primitive $`\int_0^zf(t)\,dt`$ of a univalent function $`f`$ must be normal. It is Problem 6.80 in [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200) by Hayman and Lingham.

**The answer is no.** The function

```math
f(z)=\frac{d}{dz}\left[(1-z)^{-1/20}-(1-z)^{-1/20-i/2}\right]
```

is univalent. The function in the brackets is its primitive with value 0 at the origin, and it is not normal.

## The idea

The primitive has zeros on the radius towards 1, at $`1-e^{-4\pi n}`$. Its derivative at these zeros is larger than $`1/(1-|z|)`$ by an unbounded factor, which a normal function does not allow. The derivative $`f`$ is close to a constant multiple of $`1/(1-z)`$ in logarithmic scale, and this keeps it univalent.

## Proofs and checks

- [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/campbell-primitive-univalent/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/campbell-primitive-univalent/REVIEW.md).

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3668) with Claude Opus 5.6.

**Lean status:** full. The theorem and the versions for functions without zeros and for the class $`S`$ are [proved in Lean](FORMALIZATION.md). The proof uses no computation. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3380).
