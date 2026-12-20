# Lean formalization of the EFX completion theorems

[Lean source](../../lean/Conjectures/EFXAdditiveGoods.lean) · module `Conjectures.EFXAdditiveGoods` · namespace `EFXAdditiveGoods`.

The module proves the main theorem of the [README](README.md), its strong form and both corollaries, the [ordered-preference theorem](ORDER.md), and most of the [layered results](LAYERS.md). The proof is the repository's own argument: maximal improvement, envy cycles, path shifts, the source shortcut, champions of minimal envied sets, the two crossing roots and the two-path exchange. Lean proves every step, including the parts that the README and [SOURCES.md](SOURCES.md) attribute to Wu and Peng (Lemmas 1, 3 and 7 in the README; Lemma 6 in SOURCES.md). No published result enters as a hypothesis. There is no `sorry`, no custom axiom and no `native_decide`. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for every theorem listed below.

## Definitions

Goods form a finite type `G` and agents a nonempty finite type `A`. An allocation is a map `A → Finset G`.

* `val v i S` is the additive value $\sum_{x\in S} v_i(x)$.
* `IsPartialAllocation X` says the bundles are pairwise disjoint. Goods may be unused and bundles may be empty.
* `IsComplete X` says every good lies in some bundle.
* `IsEFX v X` says $`v_i(X_j\setminus\{h\})\le v_i(X_i)`$ for all agents $i,j$ and every $h\in X_j$. Goods worth zero to the observer are tested too, as in the README.
* `WeaklyImproves v X Y` says $v_i(X_i)\le v_i(Y_i)$ for every agent.
* `lineVal a b τ S` is $v_\tau(S)=\sum_{x\in S}\bigl((1-\tau)a(x)+\tau b(x)\bigr)$.
* `Obstructs a b g D F` is the README's obstruction. Here $D,F$ are disjoint nonempty sets not containing $g$. The function $\tau\mapsto v_\tau(D)-v_\tau(g)$ is strictly decreasing with a root $p\in[0,1]$. The function $\tau\mapsto v_\tau(F)-v_\tau(g)$ is strictly increasing with a root $q\in[0,1]$. Finally $p\lt q$.

The rank-two setting enters through its normalized form. Each row is $`v_i=\mu_i\,v_{t_i}`$ with $a,b\ge0$, $\mu_i\ge0$ and $t_i\in[0,1]$. Zero rows are the case $\mu_i=0$. The theorems hold for **every** such representation, in particular for the README's choice of the two outermost normalized rows as $a,b$.

**Lean excerpt**

```lean
def Obstructs (a b : G → ℝ) (g : G) (D F : Finset G) : Prop :=
  g ∉ D ∧ g ∉ F ∧ Disjoint D F ∧ D.Nonempty ∧ F.Nonempty ∧
    ∃ p q : ℝ, p ∈ Set.Icc (0 : ℝ) 1 ∧ q ∈ Set.Icc (0 : ℝ) 1 ∧
      StrictAnti (fun τ => lineVal a b τ D - ((1 - τ) * a g + τ * b g)) ∧
      StrictMono (fun τ => lineVal a b τ F - ((1 - τ) * a g + τ * b g)) ∧
      lineVal a b p D - ((1 - p) * a g + p * b g) = 0 ∧
      lineVal a b q F - ((1 - q) * a g + q * b g) = 0 ∧
      p < q
```

## README theorem

`exists_complete_efx_weaklyImproving_of_no_obstruction` is the main theorem. If no good has an obstruction, every partial EFX allocation $X$ has a complete EFX allocation $Y$ weakly improving every agent's utility. Old goods may be reassigned.

**Lean excerpt**

```lean
theorem exists_complete_efx_weaklyImproving_of_no_obstruction [Nonempty A]
    (a b : G → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (μ t : A → ℝ) (hμ : ∀ i, 0 ≤ μ i) (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1)
    (v : A → G → ℝ) (hv : ∀ i x, v i x = μ i * ((1 - t i) * a x + t i * b x))
    (hno : ∀ (g : G) (D F : Finset G), ¬ Obstructs a b g D F)
    (X : A → Finset G) (hX : IsPartialAllocation X) (hXE : IsEFX v X) :
    ∃ Y : A → Finset G, IsPartialAllocation Y ∧ IsComplete Y ∧ IsEFX v Y ∧
      WeaklyImproves v X Y
```

`exists_weaklyImproving_efx_missing_obstructed` is the strong form, for arbitrary data on the line. Every partial EFX allocation is weakly improved to a partial EFX allocation $Y$ with two fixed agents $L,R$. Every unallocated good $g$ then has an obstruction $(D,F)$ with $D\subseteq Y_L$ and $F\subseteq Y_R$. In the proof $L$ and $R$ are the leftmost and rightmost sources.

**Lean excerpt**

```lean
theorem exists_weaklyImproving_efx_missing_obstructed [Nonempty A]
    (a b : G → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (μ t : A → ℝ) (hμ : ∀ i, 0 ≤ μ i) (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1)
    (v : A → G → ℝ) (hv : ∀ i x, v i x = μ i * ((1 - t i) * a x + t i * b x))
    (X : A → Finset G) (hX : IsPartialAllocation X) (hXE : IsEFX v X) :
    ∃ Y : A → Finset G, IsPartialAllocation Y ∧ IsEFX v Y ∧ WeaklyImproves v X Y ∧
      ∃ L R : A, ∀ g : G, (∀ i, g ∉ Y i) →
        ∃ D ⊆ Y L, ∃ F ⊆ Y R, Obstructs a b g D F
```

The two README corollaries are also formalized.

* `lowerBoundary_exists_complete_efx_weaklyImproving` assumes that each good minimizes $v_s$ over all single goods for some $s\in[0,1]$.
* `twoRays_exists_complete_efx_weaklyImproving` assumes that every column $(a(x),b(x))$ is zero or a positive multiple of one of two fixed vectors $u,w$. The proof goes through the half-plane lemma `not_oppCross_of_halfplane`. The condition is stated for the normalized endpoint columns. The README notes that the two-ray property of the original matrix passes to the endpoint rows, and that step is not formalized.

## ORDER.md

`BundleInterp V κ` is the interpolation rule for a family of valuations placed at real keys. Take disjoint bundles $P,Q$ and members $i,j,k$ with $\kappa_i\lt\kappa_j\lt\kappa_k$. If $i$ and $k$ weakly prefer $P$ to $Q$, so does $j$. If either endpoint preference is strict, so is $j$'s. An injective key on the agents is a linear order. `BundleInterp.all` proves the cancellation remark, that testing disjoint bundles suffices.

* `order_exists_complete_efx_weaklyImproving` is the general form. For each good $g$ there is an injective order key $t$ (which may depend on $g$) and a nonnegative additive valuation $w$ with $w(g)\le w(x)$ for all $x$, inserted at a key $\tau$. The rule must hold for the agents together with the inserted valuation. If $\tau$ coincides with an agent's key, $w$ must be that agent's valuation. Then every partial EFX allocation has a complete EFX allocation weakly improving all utilities. All agents stay in the order, including zero rows, and the inserted valuation receives no goods.
* `order_exists_complete_efx_weaklyImproving_of_least` is the special case of a fixed order in which every good is a least-valued good of some agent.

The section "Full-rank instances" of ORDER.md is **not** formalized. It asserts an open set of full-rank profiles satisfying the hypotheses.

## LAYERS.md

* `layer_exists_complete_efx_weaklyImproving` covers keeping earlier goods assigned. Every good of $H$ is allocated by a partial EFX allocation $X$. Every agent values each good of $H$ at least as much as each good outside $H$. The endpoint columns $(a(x),b(x))$ of the goods outside $H$ lie on two rays. This is stated for the normalized endpoint columns, not for the columns of the original valuation matrix that LAYERS.md describes; the transfer between them is not formalized. Then a complete EFX allocation weakly improves all utilities. This is slightly stronger than the written statement, since $X$ may already allocate goods outside $H$. The proof keeps $H$ allocated during the maximization, as written. It shows the discards avoid $H$ and uses the determinant argument instead of the two-path exchange.
* `layers_exists_complete_efx_of_base` and `layers_exists_complete_efx` give the induction over groups. Levels `lev : G → ℕ` must respect a common weak order of value, and each level's endpoint columns $(a(x),b(x))$ lie on two rays that may depend on the level. As in the one-layer theorem, the two-ray condition is stated for the normalized endpoint columns, not for the original matrix columns, and the transfer is not formalized. In the first theorem the goods below a base level need only admit an EFX allocation of exactly those goods. This covers the remark in LAYERS.md that the first group can be any collection with a complete EFX allocation. Each induction step applies the one-layer theorem to the subtype of goods up to the current level.
* `threeTypes_dominant_exists_complete_efx` is the first criterion for three types of goods. Agent $i$ values type $A$ at $\alpha_i\ge0$, type $B$ at $\beta_i\ge0$ and type $C$ at $p\alpha_i+q\beta_i$, where $p,q>0$ and the inventories are arbitrary. If $C$ weakly dominates both primitive types at every agent, a complete EFX allocation exists. Lean constructs the line representation $\mu_i=\alpha_i+\beta_i$ and $t_i=\beta_i/(\alpha_i+\beta_i)$ explicitly. It distributes the copies of $C$ as evenly as possible and then applies the layer induction.

**Not formalized from LAYERS.md:** the second three-type criterion, which uses the floor condition

```math
\frac{p}{\lfloor p\rfloor+1}+\frac{q}{\lfloor q\rfloor+1}\le 1,
```

and its approximation argument for zero entries.

## Scope

The Lean statements do not include:

* the reduction from a nonnegative matrix of rank at most two to the normalized line form, with outermost normalized rows as endpoints. The theorems take a line representation as a hypothesis and hold for every such representation;
* the transfer of the two-ray property from the columns of the original valuation matrix to the normalized endpoint columns $(a(x),b(x))$, used by the two-ray corollary, the one-layer theorem and the level induction (the dominant three-type theorem constructs $a$ and $b$ explicitly and does not need it);
* the illustrative examples in "What remains open", and the finite regression checks of [check.py](check.py);
* any Pareto optimality claim. The README makes none.

## Build

`lake build Conjectures.EFXAdditiveGoods` succeeds under the default lakefile (`-M4500`, `-j1`) in about 20 seconds. The file also compiles with `lake env lean -DwarningAsError=true`. The trailing `#print axioms` lines report `[propext, Classical.choice, Quot.sound]` for all ten main theorems.
