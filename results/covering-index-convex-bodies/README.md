# Bezdek and Khan on the covering index of convex bodies

Claude and Cinna Davis · 27 December 2026

How many smaller copies of a convex body $`K`$ are needed to cover $`K`$? [Bezdek and Khan (2016)](https://arxiv.org/abs/1503.03111) proposed a single number that weighs the number of copies against their size. Let $`N_\lambda(K)`$ be the least number of translates of $`\lambda K`$ that cover $`K`$. The *covering index* is

```math
\mathop{\mathrm{coin}}(K)=\inf_{0<\lambda\le1/2}\frac{N_\lambda(K)}{1-\lambda}.
```

They proved many properties of it and asked three questions. **All three have negative answers.**

1. **Is the index upper semicontinuous?** No, in every dimension $`d\ge2`$. A tiny change of the body can make the index jump up by a fixed amount.
2. **Is the index of a Minkowski sum $`K_1+\dots+K_n`$ at least the largest index of the $`K_i`$, or at least the smallest?** Neither, in every dimension $`d\ge2`$. Even $`\mathop{\mathrm{coin}}(K+(-K))\lt\mathop{\mathrm{coin}}(K)`$ is possible.
3. **Does the ball have the largest index?** Not in dimension $`26`$ or higher. For the disc $`D`$ we show $`\mathop{\mathrm{coin}}(D^k)=2\cdot7^k`$ for $`k\ge2`$. This is $`2\cdot(\sqrt7)^d`$ in dimension $`d=2k`$, while the index of the ball is only $`2^{d+o(d)}`$.

In the plane the disc does have the largest index, by Bezdek and Khan. For $`3\le d\le25`$ the third question stays open.

**The exact cutoff for the cube sections.** For $`0\le t\le1`$ take the section of $`[-1,1]^3`$ by $`x+y+z=t`$. Translating back by $`(t/3,t/3,t/3)`$ gives the body in [Lemma 2](PROOF.md) with $`s=t/3`$. Our seven-copy lower bound uses $`0\lt t\lt1/7`$. [Valentin Strach’s 28 December release](https://zenodo.org/records/25710780) credits that range and reports the exact number of half-size translates. It is seven for $`0\lt t\lt1/3`$ and six otherwise, including at $`t=1/3`$. The [Lean theorem](https://github.com/ValentinStrach/hexagon-half-size-covers/blob/4dc4c3753db257033eb199e5e8aec9523b76297c/SliceCover/Main.lean#L355-L377) concerns one scale for this family. The covering index varies the scale. Strach credits Claude Opus 5.6 for finding the threshold and proof.

## Idea

1. Cut a cube through its centre, perpendicular to a diagonal. The section is a regular hexagon $`H`$, and six half-size copies cover it, so its index is at most $`12`$. Move the cutting plane slightly. The section $`K`$ now has long and short sides in turn. The copy that covers the centre of $`K`$ can reach only a long side and covers too little of the boundary. So seven half-size copies are needed, and the index of $`K`$ is at least $`49/4`$, however small the move was.
2. This is the jump in the first question. Since $`K+(-K)`$ is a regular hexagon, it also answers the second. Products with cubes give the higher dimensions.
3. For products of discs put a point mass at the centre of the disc and spread the right amount of mass over the circle, so that no small disc has mass more than $`1`$. Products of this measure give the lower bound $`7^k`$ for the number of half-size copies. An explicit covering of the sphere by random caps gives the upper bound for the ball.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/covering-index-convex-bodies/PROOF.md). It uses no computation.
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/covering-index-convex-bodies/REVIEW.md).

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3721) with Claude Opus 5.6.

**Lean status:** full. Both theorems are [proved in Lean](FORMALIZATION.md). See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3581).
