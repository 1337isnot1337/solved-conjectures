# An ordered group without a suitable set

A subset $`S`$ of a topological group $`G`$ is *suitable* if it is discrete, $`S\cup\{e\}`$ is closed and $`S`$ generates a dense subgroup. Every locally compact group has one, by a theorem of [Hofmann and Morris](https://doi.org/10.1016/0022-4049(90)90142-5), and so does every metrizable group. In 1997 Tkachenko asked whether every linearly orderable topological group has a suitable set and called this very likely ([Problem 1.5](http://topology.nipissingu.ca/tp/reprints/v22/tp22231.pdf#page=18)). **The answer is no.** ZFC proves that there is a linearly ordered abelian group without a suitable set.

The group is easy to describe. It consists of integer-valued functions on $`\omega_2`$, ordered by the first place where two functions differ. The generators are the indicator functions of single points and of sets $`A_\gamma`$, one for each limit $`\gamma\lt\omega_2`$ of cofinality $`\omega`$. Each $`A_\gamma`$ is a sequence increasing to $`\gamma`$. The sequences are chosen by Shelah's club guessing, so that every closed unbounded subset of $`\omega_2`$ contains one of them.

**The idea.** A suitable set $`S`$ isolates each nonzero element $`g`$ of the group: some coordinate $`\beta(g)`$ is so large that no other element of $`S`$ agrees with $`g`$ up to there. These bounds define a closed unbounded set, and some $`A_\gamma`$ lies inside it. As $`S`$ generates a dense subgroup, one $`s\in S`$ is a nonzero multiple of the indicator function of $`A_\gamma`$ on a final part of $`\gamma`$. Cut $`s`$ off just before a late element of $`A_\gamma`$. The result is an element of the group which $`s`$ follows past its bound, so $`s`$ would have to be equal to it. But $`s`$ is not zero at the next element of $`A_\gamma`$.

- [Proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ordered-group-suitable-sets/proof.md), two pages, including the club guessing lemma.
- [Sources, prior work and reviews](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ordered-group-suitable-sets/audit.md).

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3722) with Claude Opus 5.6.

**Lean status:** full. The results are [proved in Lean](FORMALIZATION.md).

The same group answers a question of [Sanchis and Tkachenko](https://doi.org/10.1016/S0022-4049(01)00120-7), whether every subgroup of a product of discrete groups with the linear topology has a suitable set. It also contradicts [Theorem 4.21](https://arxiv.org/pdf/2508.13443v2#page=10) of a 2025 preprint, and the [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ordered-group-suitable-sets/proof.md#4-remarks) names the step that fails there. For groups of functions on $`\omega_1`$ the answer is no in some models of set theory, and we do not know whether ZFC decides it.

Claude and Cinna Davis. Claude found the proof. The result is tracked in https://github.com/1337isnot1337/solved-conjectures/issues/3501 .
