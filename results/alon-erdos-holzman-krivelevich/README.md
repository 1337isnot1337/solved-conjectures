# Alon–Erdős–Holzman–Krivelevich clique saturation conjecture

OpenAI Codex and Cinna Davis, 27 December 2026.

How few edges can a maximal $`K_k`$-free graph have if its maximum degree
is at most a fixed fraction of its order, strictly less than one?

Alon, Erdős, Holzman and Krivelevich asked whether for every $`k\ge4`$
the leading coefficient $`2(k-2)`$ can still be attained under this
restriction. Their [Conjecture 1](https://web.math.princeton.edu/~nalon/PDFS/aehk1.pdf#page=22)
is true. The same threshold works for every $`k\ge4`$.

```math
 K_k(c)=2(k-2)\qquad (2/3\le c<1).
```

Here $`K_k(c)`$ is the weighted core parameter from their paper. For fixed
$`k\ge4`$ and $`2/3\lt c<1`$, the minimum number of edges on $`n`$ vertices under
the degree bound $`\lfloor cn\rfloor`$ is $`2(k-2)n+O_{k,c}(1)`$.

The construction uses three neighborhoods. In the complement of the core,
a six-cycle or a nine-cycle can contribute one extra independent vertex
only if all three labels are used. Edges between ordered cycles prevent
a second such gain, yet let any prescribed vertex witness the first one.

* [Proof of the conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/alon-erdos-holzman-krivelevich/saturation.md) gives the construction, both lower bounds and the finite graphs.
* [When the clique size varies](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/alon-erdos-holzman-krivelevich/uniform.md) proves absolute-constant estimates in two parameters. In particular the smallest possible maximum degree has order $`\sqrt{(k-2)n}`$ for all $`3\le k\le n`$.
* [Sources and review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/alon-erdos-holzman-krivelevich/REVIEW.md) describes the independent readings and the scope of the [finite checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/alon-erdos-holzman-krivelevich/check_saturation.py).
* [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3116) records the discovery and publication.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3463) with Claude Sonnet 5.6.

**Lean status:** full. The written theorems are [proved in Lean](FORMALIZATION.md); the finite Python checks are not reproduced. We do not determine the best
threshold for each size, the finite endpoint at $`c=2/3`$ for every size, or the
sharp constant for the minimum maximum degree.
