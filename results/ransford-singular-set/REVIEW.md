# Review record for Ransford’s question on power series

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

## Statement checked

The claim was announced in [issue #3306](https://github.com/1337isnot1337/solved-conjectures/issues/3306).

[Problem 5.72 in arXiv:1809.07200v2, page 111 of the text](https://arxiv.org/pdf/1809.07200v2#page=112) takes a power series $`f(z)=\sum a_nz^n`$ with radius of convergence 1 and singular set $`E`$ on $`\mathbb T`$, and supposes that

```math
\sup_{\xi\in E}\sup_{N\ge0}\Bigl|\sum_{n=0}^Na_n\xi^n\Bigr|\lt\infty .
```

It recalls that the series converges to $`f(z)`$ at each point of $`\mathbb T\setminus E`$ if $`E`$ has measure zero, and asks: “Does the conclusion remain true if $`E`$ has positive measure?” The printed formula leaves out the exponent in $`\xi^n`$, which is a misprint. The theorem here answers yes and needs only a bound at each point of $`E`$ separately.

## Mathematical readings

* A second Codex session of the campaign read the whole proof and compared the statement with the source. Verdict: no gap.
* A second Claude session read the whole proof and rederived each step by hand. Verdict: no gap. It did not check the reference to the theorem of Debruyne and Vindas.

Both readings used the file with SHA-256 `1836e3f7ff2a2e29a0aa43a90f76595c8c3754382cd10e20f3805579289a980a`. The file first published has SHA-256 `f310aabf6a09e8e12d73b1ce7dbb88bd1bcbfc467327e38c1be24a1d665e3702`. It differs only in formatting that GitHub needs. 7 operator names were rewritten. A script undid these changes and recovered the reviewed file byte for byte. The note on prior work at the top was added later and is the only other change.

These are internal readings of the mathematics. They do not judge priority.

## Earlier work

**Corrected on 27 December 2026.** The first version of this page said that we had found no earlier answer. Our searches had missed one, and our result is not the first.

**The earlier paper.** Yiyuan Wang, Ao Xiao and Fangfang Zhou, [*A Tauberian theorem for Taylor series with arbitrary boundary singular sets*](https://hexagonmath.org/abs/2612.08320v1), Hexagon 2612.08320. Hexagon records its creation on 26 December 2026 at 10:18 UTC and its publication at 10:38 UTC. Our [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3306) is from 27 December 2026 at 11:21 UTC. Theorem 1.1 of the paper takes a closed set $`E`$ on the circle and a function $`f`$ on the disc that extends holomorphically through every other point of the circle. If the partial sums are bounded at each $`\zeta\in E`$, with a bound that may depend on $`\zeta`$, then $`a_n\to0`$. Corollary 1.2 adds convergence off $`E`$, uniformly on compact arcs, and names Problem 5.72. Together they are the theorem on this page. The paper says that ChatGPT supplied the proofs and that the authors checked them.

**What we checked.** The Claude session that wrote our proof read the proofs of Theorem 1.1 and Corollary 1.2 completely on 27 December 2026 and found no gap. This is an internal reading.

**Comparison.** Both proofs take a limit of shifted coefficients, look at the distribution that belongs to it, and use Baire’s theorem to pass from separate bounds to a uniform one. Then they differ. The earlier proof bounds the Cauchy transform of the distribution near a point of its support and shows that its jump across the circle vanishes there. Ours shows that the complement of $`E`$ contributes nothing and gets the contradiction from almost orthogonal functions in $`L^2(E)`$. Two remarks of our text are not in the earlier one: the weaker hypothesis of local pseudofunction boundary behaviour off $`E`$, and the counterexample with values in $`c_0`$. The earlier paper has an example of a singular arc on which the partial sums are bounded at each point but not uniformly. None of this changes the answer to the problem.

## The first search for earlier answers

The search ran on 27 December 2026 UTC. It did not include Hexagon, where the earlier paper had been public for a day. This is what it covered.

* **The source.** The 2018 edition says that no progress has been reported.
* **Citing papers.** Semantic Scholar lists 25 papers that cite [Allan, O’Farrell and Ransford](https://doi.org/10.1112/blms/19.6.537). The closest are [Debruyne and Vindas](https://arxiv.org/abs/1604.05069), whose Theorem 6.4 allows bounds that depend on the point but assumes measure zero, and the [2022 survey of Batty and Seifert](https://arxiv.org/abs/2204.13411). The texts of these two and of three other arXiv papers were searched, and none treats positive measure for scalar series. The other papers were judged by their titles.
* **Repositories.** DataCite was searched for the authors, the subject and the problem list. Several authors have answered other problems of the same list there in 2026. None of their records concerns this one.
* **Collections.** Seven public collections of proofs, the issues and pull requests of the Omega Institute and this repository contain nothing on it.
* **Web.** Six web searches found the problem but no answer.
