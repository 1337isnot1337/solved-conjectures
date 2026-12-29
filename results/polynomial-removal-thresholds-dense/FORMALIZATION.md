# Lean formalization: polynomial removal thresholds

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) formalized the result with Claude Opus 5.6 in [#3863](https://github.com/1337isnot1337/solved-conjectures/pull/3863). The written proof is by Claude and Cinna Davis.

Lean 4 and Mathlib verify the numbered results in the [written proof](PROOF.md), including both parts of Corollary 4. The Lean files prove the two published results used in the argument. The final section lists the comparisons and the remark that remain outside this formalization. The namespace is `PolynomialRemovalThresholdsDense`, and the main file is [PolynomialRemovalThresholdsDense.lean](../../lean/Conjectures/PolynomialRemovalThresholdsDense.lean).

## Definitions

These are in [Defs.lean](../../lean/Conjectures/PolynomialRemovalThresholdsDense/Defs.lean).

* `removalSet ε H γ` is the set of all $`\delta\in[0,1]`$ such that every graph with $`n`$ vertices, minimum degree at least $`\gamma n`$ and at least $`\varepsilon n^2`$ pairwise edge-disjoint copies of $`H`$ has at least $`\delta n^h`$ copies of $`H`$. A copy is an injective homomorphism, as in the written proof. `removalDensity ε H γ` is the supremum of this set, and `isGreatest_removalDensity` shows that it is a maximum.
* `polyRemovalThreshold H` is $`\delta_{\mathrm{poly}}(H)`$: the infimum of all $`\gamma\in[0,1]`$ for which some $`\mu\gt0`$ satisfies $`\delta(\varepsilon,H;\gamma)\ge\mu\varepsilon^{1/\mu}`$ for all $`\varepsilon\in(0,1]`$.
* `CircularColourable H r` says that the vertices of $`H`$ can be mapped to a circle of length 1 so that adjacent vertices have distance at least $`1/r`$. `circularChromaticNumber H` is the infimum of all such $`r\ge2`$. By `isLeast_circularChromaticNumber` it is attained for finite graphs. The definition gives the value 2 for graphs without edges.
* `circularClique p q` is the graph $`K_{p/q}`$ on $`\mathbb Z_p`$.
* `minimalImages H` is the family $`\mathcal I_H`$ of minimal finite graphs that receive a homomorphism from $`H`$. The homomorphism threshold `famHomThreshold` of a family is the definition from [HomomorphismThresholdPositivity](../../lean/Conjectures/HomomorphismThresholdPositivity/Basic.lean).

## Main results

* `theorem_1`: every finite graph $`H`$ that is not bipartite satisfies $`\delta_{\mathrm{poly}}(H)\ge1-2/\chi_c(H)`$.
* `theorem_2`: let $`p,q`$ be coprime with $`2q\lt p\lt3q`$ and let $`c\gt0`$. There is a number $`K`$, which depends only on $`p,q,c`$, with the following property. If $`G`$ has $`n`$ vertices and minimum degree at least $`(1-2q/p+c)n`$, and every subgraph with at most $`K`$ vertices is homomorphic to $`K_{p/q}`$, then $`G`$ is homomorphic to $`K_{p/q}`$.
* `theorem_3`: for the same $`p,q,c`$ there is a finite graph $`H`$ with $`\chi(H)=3`$ and $`1-2q/p\lt\delta_{\mathrm{poly}}(H)\le1-2q/p+c`$.
* `corollary_4a`: every point of $`[0,\frac13]`$ is a limit of values $`\delta_{\mathrm{poly}}(H)\in[0,\frac13]`$ of 3-chromatic graphs $`H`$.
* `corollary_4a_infinite`: infinitely many of these values lie strictly between $`\frac15`$ and $`\frac13`$.
* `corollary_4b`: if $`k\ge1`$ and $`H`$ has no homomorphism to $`C_{2k+1}`$, then $`\delta_{\mathrm{poly}}(H)\gt1/(2k+1)`$. `corollary_4b_five` is the case of $`C_5`$ and $`\frac15`$.
* `exists_between_fifth_third`: some 3-chromatic graph $`H`$ satisfies $`\frac15\lt\delta_{\mathrm{poly}}(H)\lt\frac13`$. This is the first question of the source.
* `exists_value_ne_odd_reciprocal`: some 3-chromatic graph $`H`$ has a value $`\delta_{\mathrm{poly}}(H)`$ different from $`1/(2k-1)`$ for all $`k\ge2`$. This answers Problem 5.5 of Huang and Liu.

**Lean excerpt**

```lean
theorem theorem_3 (p q : ℕ) (hco : p.Coprime q) (hpq : 2 * q < p) (hpq' : p < 3 * q)
    {c : ℝ} (hc : 0 < c) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W), H.chromaticNumber = 3 ∧
      1 - 2 * q / p < polyRemovalThreshold H ∧ polyRemovalThreshold H ≤ 1 - 2 * q / p + c

theorem corollary_4a :
    Set.Icc (0 : ℝ) (1 / 3) ⊆ closure (thresholdValues ∩ Set.Icc 0 (1 / 3))
```

Here `thresholdValues` is the set of all $`\delta_{\mathrm{poly}}(H)`$ with $`H`$ finite and $`\chi(H)=3`$.

## Lemmas and cited results

* `lemma_5` and `lemma_6` are the lemmas with these numbers: the directed cycles of tight edges in an optimal circular colouring, and Behrend's construction for weighted means.
* `polyRemovalThreshold_le_homThreshold` is Theorem 1.4 of Gishboliner, Jin and Sudakov, $`\delta_{\mathrm{poly}}(H)\le\delta_{\mathrm{hom}}(\mathcal I_H)`$, for every finite graph $`H`$ with at least one vertex.
* `multiplicative`: if $`2\le r\lt4`$ and the categorical product of two graphs has an $`r`$-circular colouring, then one of the two graphs has one. For $`r=p/q`$ this contains the theorems of Häggkvist, Hell, Miller and Neumann Lara and of Tardif that the graphs $`K_{p/q}`$ are multiplicative.
* `hom_circularClique_iff` and `chromaticNumber_eq_ceil` are the standard facts that $`H\to K_{p/q}`$ if and only if $`\chi_c(H)\le p/q`$, for $`p\ge2q\gt0`$, and that $`\chi(H)=\lceil\chi_c(H)\rceil`$ for a graph with an edge.
* `nonempty_cycleGraph_iso_circularClique`: $`K_{(2k+1)/k}`$ is isomorphic to $`C_{2k+1}`$ for $`k\ge1`$.

## Remarks

* Remark 1: `circularChromaticNumber_cycleGraph` and `circularChromaticNumber_completeGraph` give $`\chi_c(C_{2k+1})=(2k+1)/k`$ for $`k\ge1`$ and $`\chi_c(K_n)=n`$ for $`n\ge2`$. The bounds of Theorem 1 for these graphs are `polyRemovalThreshold_cycleGraph_ge` and `polyRemovalThreshold_completeGraph_ge`, that is, $`1/(2k+1)`$ for $`k\ge1`$ and $`1-2/n`$ for $`n\ge3`$.
* Remark 2: for the 8-cycle with the chords 04 and 26, `graphH8_not_hom` shows that there is no homomorphism to $`C_5`$. `circularChromaticNumber_graphH8` gives $`\chi_c(H_8)=8/3`$, and `polyRemovalThreshold_graphH8_ge` gives $`\delta_{\mathrm{poly}}(H_8)\ge\frac14`$.

## Differences from the written proof

* In the graph $`G`$ of Section 3 every set $`B_t`$ has the same size as $`V(J)`$, and the number $`N`$ of these sets is chosen large in terms of $`\gamma`$ and $`\chi_c(H)`$. The written proof chooses the share $`\alpha`$ of $`V(J)`$ in $`G`$ separately from $`N`$.
* In the proof of Theorem 2 the hull of a set of vertices of $`K_{p/q}`$ is defined as the set of common neighbours of its common neighbours, and the colours in an arc are compared by integer offsets instead of the function push.

## Not covered

* The remark at the end of Section 3, that blow-ups give the same bounds for arbitrarily large $`n`$ and fixed $`\varepsilon`$.
* The values $`\delta_{\mathrm{poly}}(C_{2k+1})=1/(2k+1)`$, $`\delta_{\mathrm{poly}}(K_3)=\frac13`$ and $`\delta_{\mathrm{poly}}(K_4)=\frac35`$ from the literature, which the written proof mentions for comparison. Only the lower bounds above are proved.
