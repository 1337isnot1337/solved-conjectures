# Lean formalization: power maps and quadratic compositions

**Partial.** This page covers part of the [power-map proof](POWER-MAPS.md) on [Erdős 509](https://www.erdosproblems.com/509). It does not prove the Erdős–Herzog–Piranian conjecture, that every monic nonconstant polynomial has a cover of cost at most $`2`$. That general statement has since been proved outside this repository by Leo Gao (see the [landing page](README.md)); the results here are separate estimates for special families.

Source: [Erdos509QuadraticPowerMaps.lean](../../lean/Conjectures/Erdos509QuadraticPowerMaps.lean), namespace `Erdos509QuadraticPowerMaps`.

## Definitions

`HasDiskCover E s` says that a finite list of closed disks, with nonnegative radii, covers the set $`E \subseteq \mathbb{C}`$ and that the radii sum to at most $`s`$. `diskCost E` is the infimum of such $`s`$ (the quantity $`H(E)`$ of the written proof). If $`E`$ has no finite disk cover, Lean's `diskCost E` is $`0`$ by convention, so the inequality below assumes $`E`$ bounded. `lemniscate P` is $`\{z : \lvert P(z)\rvert \le 1\}`$. `compList [q₁, …, q_k]` is $`q_1 \circ \cdots \circ q_k`$, and $`X`$ for the empty list.

## Theorems

**Lean excerpt**

```lean
theorem cpow_mem_diameterDisk {p A B : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hA : 0 ≤ A) (hAB : A ≤ B)
    {w : ℂ} (hw : ‖w - (((A + B) / 2 : ℝ) : ℂ)‖ ≤ (B - A) / 2) :
    ‖w ^ (p : ℂ) - (((A ^ p + B ^ p) / 2 : ℝ) : ℂ)‖ ≤ (B ^ p - A ^ p) / 2

theorem HasDiskCover.preimage_pow {E : Set ℂ} {S : ℝ} (h : HasDiskCover E S) {m : ℕ}
    (hm : 2 ≤ m) : HasDiskCover {z | z ^ m ∈ E} (((m : ℝ) * S) ^ (m : ℝ)⁻¹)

theorem diskCost_preimage_pow_le {E : Set ℂ} (hE : Bornology.IsBounded E) {m : ℕ}
    (hm : 2 ≤ m) : diskCost {z | z ^ m ∈ E} ^ m ≤ m * diskCost E

theorem hasDiskCover_comp_compList {qs : List ℂ[X]}
    (hqs : ∀ q ∈ qs, q.Monic ∧ q.natDegree = 2) {Q : ℂ[X]} {S : ℝ}
    (h : HasDiskCover (lemniscate Q) S) :
    HasDiskCover (lemniscate (Q.comp (compList qs)))
      (2 * (S / 2) ^ ((2 : ℝ) ^ qs.length)⁻¹)

theorem hasDiskCover_quadratic_composition {qs : List ℂ[X]}
    (hqs : ∀ q ∈ qs, q.Monic ∧ q.natDegree = 2) :
    HasDiskCover (lemniscate (compList qs))
      ((2 : ℝ) ^ (1 - ((compList qs).natDegree : ℝ)⁻¹))

theorem exists_quadratic_composition_sharp (k : ℕ) :
    ∃ qs : List ℂ[X], qs.length = k ∧ (∀ q ∈ qs, q.Monic ∧ q.natDegree = 2) ∧
      (compList qs).natDegree = 2 ^ k ∧
      ∀ s, HasDiskCover (lemniscate (compList qs)) s →
        (2 : ℝ) ^ (1 - ((2 : ℝ) ^ k)⁻¹) ≤ s

theorem isGreatest_diskCost_quadratic_composition (k : ℕ) :
    IsGreatest {c | ∃ qs : List ℂ[X], qs.length = k ∧ (∀ q ∈ qs, q.Monic ∧ q.natDegree = 2) ∧
      c = diskCost (lemniscate (compList qs))} ((2 : ℝ) ^ (1 - ((2 : ℝ) ^ k)⁻¹))
```

In words:

- For $`0 \lt p \lt 1`$ the principal power maps the closed disk with diameter $`[A,B]`$, $`0 \le A \le B`$, into the closed disk with diameter $`[A^p, B^p]`$.
- For $`m \ge 2`$, a cover of $`E`$ of cost $`S`$ gives a cover of its inverse image under $`z \mapsto z^m`$ of cost at most $`(mS)^{1/m}`$. For bounded $`E`$ this gives $`H(\{z : z^m \in E\})^m \le m H(E)`$.
- Precomposing $`Q`$ with $`k`$ monic quadratics turns a cover of its lemniscate of cost $`S`$ into one of cost at most $`2 (S/2)^{1/2^k}`$.
- If a composition of monic quadratics has degree $`n`$, its lemniscate has a cover of cost at most $`2^{1-1/n}`$.
- For every $`k`$, the largest value of $`H`$ over lemniscates of compositions of $`k`$ monic quadratics is exactly $`2^{1-1/2^k}`$.

The extremal composition is $`q_0 \circ \cdots \circ q_{k-1}`$ with $`q_h(x) = x^2 - r_h`$ and $`r_h = 2^{1-1/2^h}`$. The lower bound uses only that its lemniscate contains the real segment $`[-r_k, r_k]`$. Lean does not identify it with a rescaled Chebyshev polynomial.

## Not covered

- Optimality of the factor $`m`$ in the inverse-image inequality (the construction $`E_N`$ and its radial measure argument).
- The rotational-symmetry corollary, which uses Pommerenke's $`2.59`$ estimate.
- The collinear-zeros, strip and two-component results, including the transfer of the collinear estimate through quadratic precompositions.

## Relation to other Lean proofs

Public Lean developments of the general Erdős 509 bound are linked from the [landing page](README.md) (Leo Gao) and at [ZENUE12/erdos-509-palomar](https://github.com/ZENUE12/erdos-509-palomar). Their radius bound is the degree-independent constant $`2`$, which does not imply the degree-dependent bound $`2^{1-1/n}`$ or the inverse-image inequality above. These developments were not built or audited here, and nothing from them is used.
