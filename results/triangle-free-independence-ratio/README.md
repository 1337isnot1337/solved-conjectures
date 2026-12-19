# Davies–Jenssen–Perkins–Roberts independence ratio

**Partial result.** Let $`G`$ be a nonempty triangle-free graph on $`n`$ vertices. Write $`a`$ for its independence number and $`m`$ for the mean size of a uniformly random independent set $`I`$, including the empty set. [Conjecture 1](https://arxiv.org/pdf/1606.01043v2#page=10) asks whether $`a\ge4m/3`$ always holds.

We prove

```math
289m\lt n+208a.
```

In particular $`a>4m/3`$ if $`a/n\ge4/35`$. This includes all maximum degrees up to 21 and all graph orders up to 192. At smaller independence densities, the proof gives a gain of order at least $`\log\log(n/a)/\log(n/a)`$ over the mean, as a fraction of the mean. The uniform factor in the conjecture remains open.

The proof keeps every vertex of $`I`$ and adds others. We determine the best possible **order** of the guaranteed expected gain under that restriction. On a sequence of graphs with girth tending to infinity, the expected largest possible addition divided by $`m`$ is asymptotic to $`2\log\log(n/a)/\log(n/a)`$, even though $`a/m\to2`$. On this sequence an increase by a fixed fraction of the sample size typically requires deleting at least that fraction up to a vanishing error.

* [Density bound and simultaneous local extension at arbitrary activities](PROOF.md)
* [Limits on extensions and exchanges in graphs of large girth](LIMIT.md)
* [Original question, sources and author checks](AUDIT.md)
* [Exact small-graph checks](check.py) · [Open research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1919)

These are written partial theorems with computational cross-checks. No independent mathematical review or external refereeing.

**Lean status:** partial. The [linear bound](FORMALIZATION.md) is formalized in Lean with the Radziszowski–Kreher edge bound as an explicit hypothesis; the local extension and the large-girth limit remain written.
