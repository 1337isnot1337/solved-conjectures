# Lean formalization of the cycle-set bounds

The module [Erdos84CycleSets](../../lean/Conjectures/Erdos84CycleSets.lean) and its submodules prove every theorem and named lemma of this directory. No published result is assumed. The projection theorem of Katz and Tao, which the written proof cites, is proved in Lean for rational slopes, the case that is used.

## What is counted

`cycleLengths G` is the set of lengths of the cycles of a Mathlib `SimpleGraph`, where a cycle is a closed walk with `IsCycle`. `numSpectra n` is the number of different sets `cycleLengths G` for graphs on `Fin n`. This is $`f(n)`$. Write $`L=\lceil\log_2 n\rceil`$, in Lean `Nat.clog 2 n`, and $`k=\lceil\sqrt L\rceil`$, in Lean `rootLog n`. Let $`\alpha`$ be the root of $`x^3-4x+2`$ in $`(1,2)`$.

## Bounds for the number of cycle sets

* `power_saving`: for every $`\theta\lt 1/\alpha`$ and all sufficiently large $`n`$, depending on $`\theta`$, $`f(n)\le 2^{n-n^\theta}`$.
* `power_saving_explicit`: the same for $`\theta=0.5969`$.
* `existsUnique_root`: the root $`\alpha`$ exists, is unique in $`(1,2)`$ and lies between 1.67513 and 1.67514.
* `sqrt_saving`: for every real $`\eta`$ and all sufficiently large $`n`$, depending on $`\eta`$, $`f(n)\le 2^{n-\eta\sqrt n}`$. Lean derives this from the power bound. It contains the theorem of [the square-root note](SQUARE-ROOT.md), which asserts it for some $`\eta\gt 0`$.
* `lower_bound`: $`2^{n/2}\le f(n)`$ for every even $`n\ge 4`$.
* `tendsto_numSpectra_div`: $`f(n)/2^n`$ tends to $`0`$. This was known from earlier work.
* `numSpectra_of_lt_three` and `numSpectra_three` check the definition: $`f(n)=1`$ for $`n\lt 3`$ and $`f(3)=2`$.

**Lean excerpt**

```lean
theorem power_saving {α : ℝ} (h1 : 1 < α) (h2 : α < 2) (hroot : α ^ 3 - 4 * α + 2 = 0) {θ : ℝ}
    (hθ : θ < 1 / α) :
    ∀ᶠ n : ℕ in atTop, (numSpectra n : ℝ) ≤ 2 ^ ((n : ℝ) - (n : ℝ) ^ θ)
```

## Steps of the power bound

* `support_lemma` is the lemma of [the note on endpoints](ENDPOINTS.md). There is an absolute constant $`C`$ such that for all large $`n`$ and all $`q`$ with $`n^{0.49}\le q\le n`$ the following holds. If the cycle lengths of a graph on $`n`$ vertices contain no certificate, then for every cycle longer than $`n-q`$ the edges not on that cycle have together at most $`Cq^{5/3}L^{12}`$ endpoints.
* `thinning_lemma` is the lemma of [the note on thinning](THINNING.md), with the same parameters $`2^k`$ and $`2^{8k}`$. It holds for all sufficiently large $`n`$.
* `few_rich` is the count of Section 2 of [the power bound](POWER.md). Fix $`\beta\gt\alpha`$ and $`\varepsilon,\delta\gt 0`$. For all large $`n`$ and all $`q`$ with $`n^\varepsilon\le q\le n`$, at most $`2^{n-q+\delta q}`$ subsets of $`\{1,\ldots,n\}`$ have more than $`q^\beta`$ rich elements.
* `katz_tao` is the projection theorem. For every $`\beta\gt\alpha`$ there is a finite set of slopes in $`\mathbb Q\cup\{\infty\}`$ other than $`-1`$ such that every finite nonempty subset of $`\mathbb Q^2`$ has at most $`N^\beta`$ projections of slope $`-1`$, where $`N`$ is the largest number of projections for a slope in the set.

`NoCertificate n q L S` says that no certificate with at least $`q`$ lengths is contained in $`S`$. The two kinds of certificate are those of Section 1 of [the square-root note](SQUARE-ROOT.md).

## Counting links

`LinkFamily c h s w F` says that `F` is a set of links of length $`s\in\{1,2\}`$ on the rim $`c(1),\ldots,c(h)`$. A link of length two passes through the outside vertex given by its left endpoint, and different left endpoints use different outside vertices.

* `cut_lemma` is the lemma of [the note on one cut](CUT.md). There is an absolute constant $`C`$ such that for all large $`n`$, all $`q`$ with $`n^{0.49}\le q\le n`$ and all $`m\ge q^2/L^8`$, every collection of admissible sets of $`m`$ links across a fixed cut has base-two logarithm at most

```math
C\,m\left(1+\max\{0,\log_2(q^2/m)\}\right)^2 .
```

The written lemma assumes $`m\le C_0q^2`$ and allows the constant to depend on $`C_0`$. Lean needs no upper bound for $`m`$.

* `encoding_bound` is the encoding bound of Section 2 of [the square-root note](SQUARE-ROOT.md). There is an absolute constant $`C`$ such that, in the same range of $`n`$ and $`q`$ and for a fixed rim, link length and choice of outside vertices, the sets of links that produce no certificate have at most $`Cq^2`$ members, and there are at most $`2^{Cq^2}`$ such sets.
* `Links.card_cut` and `Links.card_large_nodes` are the two node bounds of Sections 2.1 and 2.2 there, for families in which any $`q/D`$ links give fewer than $`q`$ cycle lengths. With $`D=L^2`$ and $`q\ge2000L^4`$ there are at most $`2560q^2`$ links at one cut. For $`q\ge6400D^2`$ and $`u\ge(6400D^2+1)^2`$, at most $`1100q/\sqrt u`$ pairwise disjoint nodes store at least $`u`$ links, if no node stores more than $`2560q^2`$. With $`D=L^2`$ this covers the written range $`u\ge L^{16}`$ for large $`n`$.
* `Links.node_cert_bound` and `Links.node_path_bound` are the certificate bound and the path bound of Section 1 of [the note on endpoints](ENDPOINTS.md), for links with distinct left endpoints. Distinct right endpoints are treated by reflecting the rim, in `card_links_le_right`.
* `exists_small_subarray` is the greedy array estimate of Section 2 of [the note on one cut](CUT.md).

## Hamiltonian graphs with extra edges

* `weighted_cover` is the theorem of [the weighted estimate](WEIGHT.md). There is an absolute constant $`\eta\gt 0`$ such that for all large $`n`$ and every integer $`p\ge(\log_2 n)^9`$ there is a family of subsets of $`\{3,\ldots,n\}`$ whose weights $`2^{-|S|}`$ have sum at most $`2^{-\eta\sqrt p}`$. The cycle lengths of every Hamiltonian graph with $`n`$ vertices and at least $`n+p`$ edges contain a member of the family.
* `weighted_cover_sharp`: if $`1\le p\le\binom n2-n`$, every family with this covering property has total weight at least $`2^{-13\sqrt p}`$.

## Differences from the written proofs

The Katz–Tao theorem is proved with an entropy argument. The proof of `cut_lemma` uses lists for one base size and repeats the covering step, where the written proof varies the base size. The proof of `weighted_cover` allows certificates with at most $`q/(100L)`$ links.

## What is not covered

The value $`f(11)=247`$ is an external computation and is not formalized. Erdős and Faudree's question whether $`f(n)/2^{n/2}`$ tends to infinity remains open.

All listed theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
