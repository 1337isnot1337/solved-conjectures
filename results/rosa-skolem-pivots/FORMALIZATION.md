# Lean formalization of Skolem pivots and the linear Rosa bound

The modules formalize the negative answer to Question 2, the combinatorial core of the Question 1 argument, the necessity of both coverage tests, and the [linear bound](linear.md) for Rosa's conjecture at a hub. The linear bound is conditional only on the published existence half of Simpson's theorem, which enters as an explicit hypothesis. There is no `sorry`, no custom axiom and no `native_decide`. Every main theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

A triangular cactus of order $`n`$ is presented by attachment. `IsTriCactus n par` says $`\mathrm{par}(k)\le 2k`$ for $`k\lt n`$. Triangle $`k`$ is `tri par k` $`=\{\mathrm{par}(k),2k+1,2k+2\}`$ on the vertices $`0,\dots,2n`$. Every triangular cactus has such a presentation, and any chosen vertex can serve as the root $`0`$.

`SkolemSeq n` is an ordinary or hooked Skolem sequence of order $`n`$. It is stored as left positions $`a_i`$ with right positions $`a_i+i`$, on the positions $`1,\dots,2n`$, or on $`1,\dots,2n-1`$ and $`2n+1`$ when hooked. `SkolemSeq.triple` lists the four permitted triples of index $`i`$: the base forms $`\{0,n+a_i,n+a_i+i\}`$ and $`\{0,i,n+a_i+i\}`$, and their pivots, the translates by $`i`$. `FormValid` allows a pivot exactly when its top label $`n+a_i+2i`$ is in the label range: $`a_i+2i\le 2n`$ for an ordinary sequence and $`a_i+2i\le 2n+1`$ for a hooked one (`PivotTop`). This is the bound gracefulness forces, and no other compatibility condition is imposed, as in [proof.md](proof.md). In particular a hooked pivot with $`a_i+2i=2n`$, top label $`3n`$, is allowed. `PivotLabelable n par` asks for one Skolem sequence $`S`$, injective vertex labels, distinct indices in $`[1,n]`$ and a valid form for each triangle, such that the label set of every triangle is exactly its triple.

`IsRosaLabelling n par f` asks for injective labels on $`0,\dots,2n`$, all at most $`3n`$ (or $`3n+1`$ when $`n\equiv2,3\pmod 4`$), whose $`3n`$ edge differences are distinct and form Rosa's predicted set. That set is $`\{1,\dots,3n\}`$ for $`n\equiv0,1\pmod4`$, and $`\{1,\dots,3n-1\}\cup\{3n+1\}`$ otherwise. `pendants n par` counts the triangles missing vertex $`0`$.

## Question 2

`RosaSkolemPivots.windmill_not_pivot_labelable` proves that for every $`m\ge5`$ the windmill `wpar m` of order $`4m`$ is not pivot-labelable. It has $`3m`$ vanes at the hub, one pendant on a vane, two triangles at each new corner of that pendant, and $`m-5`$ further pendants on another vane. No single ordinary or hooked Skolem sequence labels it with base forms and pivots. In particular no collection of sequences covers all order-$`4m`$ windmills with $`m`$ pendants.

**Lean excerpt**

```lean
theorem windmill_not_pivot_labelable (m : ℕ) (hm : 5 ≤ m) : ¬ PivotLabelable (4 * m) (wpar m)
```

## Question 1 and the coverage tests

`hub_label_zero` is the large-hub lemma. For $`n\ge12`$ and $`4m\le n`$, a vertex on at least $`n-m`$ triangles gets label $`0`$ in every pivot labelling. `heavy_meets` and `disjoint_heavy_card_le` handle labellings in which the triangles of a finite set $`E`$ may ignore the rules. No validity condition is imposed on the non-exceptional pivots here. A triangle whose three corners each lie on at least three triangles contains the vertex labelled $`0`$ or meets an exceptional triangle $`e\in E`$ with $`e<n`$. Hence a family of pairwise vertex-disjoint such triangles has at most $`1+3\lvert E\cap[0,n)\rvert`$ members, so indices in $`E`$ that are not triangles do not loosen the bound.

**Lean excerpt**

```lean
theorem disjoint_heavy_card_le {n : ℕ} {par : ℕ → ℕ} {E : Finset ℕ} {S : SkolemSeq n}
    {σ : ℕ → ℕ} {φ : ℕ → Form} {f : ℕ → ℕ} (hc : IsTriCactus n par)
    (L : PivotLabellingExc n par E S σ φ f) (D : Finset ℕ)
    (hD : D ⊆ range n) (hheavy : ∀ k ∈ D, IsHeavy n par k)
    (hdisj : ∀ k ∈ D, ∀ k' ∈ D, k ≠ k' → ∀ w, w ∈ tri par k → w ∉ tri par k') :
    D.card ≤ 1 + 3 * (E.filter (· < n)).card
```

`path_criterion_necessary` proves that the path test is necessary. If a vertex $`z`$ lies on at least $`n-m`$ triangles, a pivot-labelable cactus satisfies `PathCriterion n par z`. The triangles avoiding $`z`$ then split into paths. Consecutive triangles share a corner lying on just those two, and the terminal triangle of each path has a private corner. `private_corner_necessary` gives the first-form test: with the standard form and its pivot only, every triangle avoiding $`z`$ has a private corner.

**Lean excerpt**

```lean
theorem path_criterion_necessary {n : ℕ} {par : ℕ → ℕ} (hc : IsTriCactus n par) (hn : 12 ≤ n)
    {m : ℕ} (hm : 4 * m ≤ n) (z : ℕ) (hz : z ≤ 2 * n) (hzw : n - m ≤ incidence n par z)
    (h : PivotLabelable n par) : PathCriterion n par z
```

## The linear bound

`RosaSkolemPivots.rosa_linear_hub` is the theorem of [linear.md](linear.md). Suppose $`1\le m`$ triangles miss the hub and $`n\ge50m+49`$. Then the cactus has a labelling realizing Rosa's predicted differences, with the hub labelled $`0`$. The whole construction is proved for every $`n`$, with no finite enumeration. That covers the three-step sequence (`fullSeq`, `prefix_exists`), the greedy high/low labelling and the vane exchange (`linear_construction`), and the difference count (`rosa_of_translates`). `sChoice` is the parameter $`s=(h-1)/2`$ of the written proof.

**Lean excerpt**

```lean
theorem rosa_linear_hub (hSimp : SimpsonExistence) (n : ℕ) (par : ℕ → ℕ)
    (hc : IsTriCactus n par) (hm : 1 ≤ pendants n par)
    (hn : 50 * pendants n par + 49 ≤ n) :
    ∃ f, IsRosaLabelling n par f ∧ f 0 = 0
```

`SimpsonExistence` states the existence half of Simpson's theorem for Langford sequences of defect $`d`$ with $`L\ge 2d-1`$ pairs, in the form of Dyer et al., Theorem 2.2. It is a hypothesis, not an axiom. The construction uses it twice: for $`d=1`$, a Skolem sequence of order $`s`$, and for $`d=11s+6`$ with $`n-11s-5`$ pairs.

## Not covered

* The exponential decay in Question 1 is not formalized. That needs the counting of cacti and the asymptotic estimate. Only the deterministic bound $`1+3\lvert E\cap[0,n)\rvert`$ on disjoint heavy triangles is formalized.
* The multiset counting formula of Question 3 and the counts 4,764, 2,186 and 4,639 are not formalized.
* Only necessity of the path and private-corner tests is formalized. Sufficiency after adding vanes, from [construction.md](construction.md), is not formalized.
* The finite supplement to Question 2 for $`1\le m\le4`$ is not formalized.
* The case $`m=0`$, the classical windmill construction, and the sharper per-type bound such as order 412 for eight pendants are not formalized.
* Simpson's theorem is assumed, not proved. An [external Lean proof](README.md#external-lean-proof-of-the-mission-goal) of the linear bound does not assume it.

## Integration status

The root module `Conjectures.RosaSkolemPivots` is not yet imported by `lean/Conjectures.lean` and is not yet listed in the axiom audit or kernel-recheck scripts. The result's landing page does not yet link this page or record the partial Lean status.

[Lean source: root](../../lean/Conjectures/RosaSkolemPivots.lean) · [definitions and pivot obstructions](../../lean/Conjectures/RosaSkolemPivots/Basic.lean) · [linear bound](../../lean/Conjectures/RosaSkolemPivots/Linear.lean)
