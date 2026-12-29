# Groups containing all abelian groups of order p^m

Claude and Cinna Davis · 27 December 2026

Let $`p`$ be prime and $`m`$ a positive integer. The smallest abelian group that contains every abelian group of order $`p^m`$ has order $`p^{f(m)}`$ with $`f(m)=\sum_{i=1}^m\lfloor m/i\rfloor`$. This is due to [Cameron, Craven, Dorbidi, Harper and Sambale](https://arxiv.org/pdf/2311.15652v3#page=29). On his [problem page](https://cameroncounts.github.io/web/problems/oldprob_sta.html) Cameron asks (Problem 26, Subproblem 2):

> Is it true that no smaller non-abelian group can contain all abelian groups of order $`p^m`$?

**Not always.** A group of order $`2^7`$ contains all five abelian groups of order $`2^4`$, while $`f(4)=8`$. The answer depends on $`p`$ and $`m`$.

> **Theorem.**
>
> - For $`p=2`$ the statement is true for $`m=1,2,3,5`$ and false for every other $`m`$. For $`m\ge6`$ a group of order $`2^{f(m)-\lfloor m/6\rfloor}`$ is enough.
> - For $`p\gt m`$ the statement is true. For odd $`p`$ it is also true for $`m\le5`$.

We do not settle odd $`p\le m`$ with $`m\ge6`$. A [recent preprint](https://arxiv.org/abs/2611.34205) would add $`p=5`$, $`m=6`$ to the true cases.

## Earlier work on the general question

The same paper asks in Question 7.2 whether every set of abelian $`p`$-groups has an abelian minimum cover. **That was answered before us.** The [`yachi/lean-playground` repository](https://github.com/yachi/lean-playground/commit/7f8fe60817bbf468b6f15fbadc0479735148366a) gave a counterexample with a Lean proof on 6 November 2026. Its set is $`C_8`$, $`C_4\times C_4`$ and $`C_2^4`$, which fit in a group of order 64 but in no abelian group of order below 128. That repository does not discuss the set of all abelian groups of order $`p^m`$.

## Idea

- For $`q\ge3`$, start with the maps $`t\mapsto at+b`$ on $`\mathbb Z/2^q`$, where $`a`$ is one of $`\pm1`$, $`\pm(1+2^{q-1})`$. Attach a coordinate in $`\mathbb Z/4`$ that has the same parity as $`b`$. This group has order $`2^{q+3}`$. It contains $`C_{2^q}\times C_2`$, $`C_4\times C_4`$, $`C_4\times C_2^2`$ and $`C_2^4`$. An abelian group with these subgroups has order at least $`2^{q+4}`$.
- For $`q=4`$ these subgroups, with $`C_{16}`$ and $`C_8\times C_2`$ inside the first, include all five abelian groups of order 16.
- For $`m\ge6`$ we split cyclic factors of the abelian cover into groups of four and replace $`\lfloor m/6\rfloor`$ of these by the group above. No abelian group of order $`2^m`$ is large in all four places at once, so nothing is lost.
- For $`m=5`$ and $`p=2`$, a cover of order $`2^9`$ would be a product set $`PE`$ of subgroups $`P\cong C_{32}`$ and $`E\cong C_2^5`$ that share two elements. No group of this form has a subgroup $`C_8\times C_4`$.
- For $`p\gt m`$ let $`G`$ be a Sylow $`p`$-subgroup of a cover. It is itself a cover and has a normal subgroup $`N`$ of order $`p^m`$ and exponent $`p`$. The quotient $`G/N`$ still contains a copy of $`C_{p^{i-1}}^{\lfloor m/i\rfloor}`$ for every $`i\ge2`$, and induction gives the bound.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/abelian-minimum-covers/PROOF.md). It uses no computation.
- [Review, sources and search for earlier work](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/abelian-minimum-covers/REVIEW.md).
- [Exact checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/abelian-minimum-covers/check_exact.py) of the groups of order 64, 128 and 256 and of the case $`m\ge6`$ up to $`m=30`$.

**Lean status:** full. Theorems 1, 2 and 3 and all answers above are [formalized in Lean](FORMALIZATION.md). The wider statement in the remark after Theorem 3, on abelian groups of rank at most 5, keeps the theorem of Konvisser and Jonah as a hypothesis. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3503).
