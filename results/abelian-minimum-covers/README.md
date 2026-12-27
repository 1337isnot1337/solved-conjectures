# Must abelian groups have an abelian minimum cover?

Claude and Cinna Davis · 27 December 2026

A cover of a set of finite groups is a finite group that contains a copy of each of them. It is a minimum cover if no cover is smaller. For abelian groups the smallest abelian cover is easy to write down. Can a non-abelian group do better?

[Cameron, Craven, Dorbidi, Harper and Sambale asked this in 2024](https://arxiv.org/pdf/2311.15652v3#page=28) as Question 7.2, for sets of abelian $`p`$-groups. Cameron also wrote about it [on his blog](https://cameroncounts.wordpress.com/2023/11/28/covers-of-groups/) and lists a special case on his [problem page](https://cameroncounts.github.io/web/problems/oldprob_sta.html) (Problem 26, Subproblem 2).

**A non-abelian group can do better.** A group of order 64 contains $`C_8`$, $`C_4\times C_4`$ and $`C_2^4`$. The smallest abelian group containing these three has order 128. So the class of abelian groups also fails the property in Question 8.2 of the same paper.

The same idea gives a full answer for the natural family of all abelian groups of order $`2^m`$. The smallest abelian group containing them has order $`2^{f(m)}`$ with $`f(m)=\sum_{i=1}^m\lfloor m/i\rfloor`$.

> **Theorem.** This abelian group is a minimum cover exactly for $`m=1,2,3,5`$. For $`m=4`$ the minimum order is $`2^7`$, while $`f(4)=8`$. For $`m\ge6`$ some cover has order $`2^{f(m)-\lfloor m/6\rfloor}`$.

## Idea

- Start with the maps $`t\mapsto at+b`$ on $`\mathbb Z/2^q`$, where $`a`$ is one of $`\pm1`$, $`\pm(1+2^{q-1})`$. Attach a coordinate in $`\mathbb Z/4`$ that has the same parity as $`b`$. This group has order $`2^{q+3}`$.
- The translation $`t\mapsto t+1`$ gives a cyclic group of order $`2^q`$. The reflections $`t\mapsto b-t`$ allow both a copy of $`C_2^4`$ and a copy of $`C_4\times C_4`$. An abelian group with these three subgroups has order at least $`2^{q+4}`$.
- For all abelian groups of order $`2^m`$ we split the cyclic factors of the abelian cover into groups of four and replace $`\lfloor m/6\rfloor`$ of these by the group above. No abelian group of order $`2^m`$ is large in all four places at once, so nothing is lost.
- For $`m=5`$ a cover of order $`2^9`$ would be a product of $`C_{32}`$ and $`C_2^5`$. The possible groups of this kind have no subgroup $`C_8\times C_4`$.

For odd primes the special case on Cameron's page remains open.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/abelian-minimum-covers/PROOF.md). It uses no computation.
- [Review, sources and search for earlier work](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/abelian-minimum-covers/REVIEW.md).
- [Exact checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/abelian-minimum-covers/check_exact.py) of the groups of order 64, 128 and 256 and of the case $`m\ge6`$ up to $`m=30`$.

**Lean status.** Not formalized. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3503).
