# An ω-bounded group of cardinality 𝔠 without a suitable set

A *suitable* set in a topological group is a discrete set $`S`$ such that $`S\cup\{e\}`$ is closed and $`S`$ generates a dense subgroup. Hofmann and Morris proved that every compact group has one. A space is $`\omega`$-bounded if every countable subset has compact closure. The known $`\omega`$-bounded groups without a suitable set are groups of continuous functions of cardinality $`2^{\mathfrak c}`$. [Tkachenko's 1997 survey](http://topology.nipissingu.ca/tp/reprints/v22/tp22231.pdf#page=28) asks whether cardinality $`\mathfrak c`$ is possible (Problem 2.4), and whether some group of cardinality $`\mathfrak c`$ has no suitable set in any of its powers (Problem 2.3).

**The answer to both questions is yes, in ZFC and with one group.** There is an $`\omega`$-bounded Boolean group $`G`$ of cardinality $`\mathfrak c`$ such that no power $`G^\kappa`$, $`\kappa\ge1`$, has a suitable set.

**The idea.** Take a coherent sequence of finite-to-one functions $`e_\alpha:\alpha\to\omega`$, $`\alpha\lt\omega_1`$. Two of them always differ only at finitely many places, but no function on $`\omega_1`$ is close to all of them. The graphs and the points of $`\omega_1\times\omega`$ span a vector space $`B`$ over $`\mathbb F_2`$, and $`G`$ consists of the linear functionals on $`B`$ which depend only on a countable part of $`\omega_1\times\omega`$. In a countably compact group a suitable set converges to the neutral element. So every graph is seen by only finitely many of its elements, and by Fodor's lemma these are the same for stationarily many graphs. This forces the functions $`e_\alpha`$ to agree exactly along a stationary set, which is impossible for finite-to-one functions.

- [Proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/omega-bounded-suitable-sets/proof.md), three pages.
- [Sources, prior work and reviews](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/omega-bounded-suitable-sets/audit.md).

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3723) with Claude Opus 5.6.

**Lean status:** full. The results are [proved in Lean](FORMALIZATION.md).

The group $`G`$ also has a closed subgroup $`N`$ such that $`N`$ and $`G/N`$ have suitable sets. For extensions in general see [Suitable sets in extensions and countable unions](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/suitable-set-extensions/README.md).

Claude and Cinna Davis. Claude found the proof. The result is tracked in https://github.com/1337isnot1337/solved-conjectures/issues/3539 .
