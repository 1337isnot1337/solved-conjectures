# Lean formalization of the linear chord fraction disproof

The target is the theorem of the [written disproof](PROOF.md): for every $d\ge1$, every $\varepsilon\gt0$ and every girth bound $g$ there are arbitrarily large finite simple bipartite graphs of minimum degree at least $d$ and girth greater than $g$ in which every cycle of length $\ell$ has fewer than $\varepsilon\ell$ chords. The final statement is `LinearChordFraction.linear_chord_fraction`. It is proved completely in Lean, with no hypotheses beyond those of the theorem, and `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`.

**Lean excerpt**

```lean
theorem linear_chord_fraction (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) (g N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      N ≤ Fintype.card V ∧ G.IsBipartite ∧ (∀ v, d ≤ G.degree v) ∧
      (∀ (u : V) (c : G.Walk u u), c.IsCycle → g < c.length) ∧
      ∀ (u : V) (c : G.Walk u u), c.IsCycle → ((chords G c).card : ℝ) < ε * c.length
```

All graph notions are Mathlib's: `SimpleGraph`, `SimpleGraph.IsBipartite` (a proper 2-colouring), `SimpleGraph.degree`, `SimpleGraph.Walk.IsCycle` and `SimpleGraph.Walk.length`. The length of a cycle equals its number of vertices. The only new definition in the statement is `LinearChordFraction.chords G c`: the edges of `G` whose two endpoints lie on the support of `c` and which are not edges of `c`. For a cycle these are exactly the chords. The statement allows every girth bound `g`, which includes the range $g_0\ge3$ of the written theorem.

## Structure

The proof follows the four sections of the written proof. All auxiliary graphs are graphs on the natural numbers with finite vertex sets. `ep G W` counts ordered adjacent pairs in `W`, which is twice the edge count $e_G(W)$.

* **Section 1, matching lemma.** `matching_lemma` in [`Matching.lean`](../../lean/Conjectures/LinearChordFraction/Matching.lean). The random bijection is replaced by an averaging argument over all permutations of `Fin b`. `perm_count` in [`Perm.lean`](../../lean/Conjectures/LinearChordFraction/Perm.lean) bounds the permutations that send a set $X$ into a set $J$. The count of the possible sets, by components with spanning-tree traversals, is the generating-function bound `sum_powerset_rt_le` in [`Components.lean`](../../lean/Conjectures/LinearChordFraction/Components.lean). One designated vertex is deleted from each violating set.
* **Section 2, deterministic estimate.** `claim` in [`Claim.lean`](../../lean/Conjectures/LinearChordFraction/Claim.lean), with the hypotheses 1–4 collected in the structure `Struct`. The path-cover property $P(\tau,C)$ is `PP`; path covers are the linear forests `LinForest`, and the path count is $\lvert W\rvert-e(F)$. The tail removal and the cut at the critical piece are `tail_bound` and `cut_bound` in [`Cut.lean`](../../lean/Conjectures/LinearChordFraction/Cut.lean), with the separation lemma `lemmaB` in [`LemmaB.lean`](../../lean/Conjectures/LinearChordFraction/LemmaB.lean).
* **Section 3, construction.** The induction statement is `IndStmt r C`, and `ind_all n : IndStmt (n + 1) (Cc n)` in [`Base.lean`](../../lean/Conjectures/LinearChordFraction/Base.lean) proves it for every $r\ge1$ with $C_1=1$ and $C_{r+1}=10(C_r+r+1)$. The star base case is `ind_base` and the inductive step is `ind_step` in [`Step.lean`](../../lean/Conjectures/LinearChordFraction/Step.lean). One attachment is `attach` in [`Attach.lean`](../../lean/Conjectures/LinearChordFraction/Attach.lean). The recursive partition of depth $K$ is `node` and `children`, and the rounds are `rounds` in [`Node.lean`](../../lean/Conjectures/LinearChordFraction/Node.lean). The greedy distance colouring is `color_exists`, and the separation-on-entry argument (the first new edge leaves an earlier sibling's site) is `sep_extend` in [`Extend.lean`](../../lean/Conjectures/LinearChordFraction/Extend.lean).
* **Section 4, cycles.** `prune`, `path_forest`, `card_pairs` and `chords_count` in [`Cycles.lean`](../../lean/Conjectures/LinearChordFraction/Cycles.lean) and [`Pairs.lean`](../../lean/Conjectures/LinearChordFraction/Pairs.lean), and the main theorem in [`LinearChordFraction.lean`](../../lean/Conjectures/LinearChordFraction.lean).

## Differences from the written argument

The formal proof follows the written construction and its estimates. It makes the following routine changes.

* Uniform constants replace the subsequence argument of Section 3. Every lemma of the construction has the form "for all constants of the invariant there are new constants and a threshold $M_0$ such that for every $m\ge M_0$ …". The invariant is `Inv`, and its constants are recorded in `Cst`.
* Colour classes are never discarded. Every leaf of the partition is processed, and a leaf set smaller than $\varepsilon' m$ is simply left unattached. This loses at most $\varepsilon' m$ vertices per leaf, which plays the role of the skipped children of limit zero.
* The matching lemma's deletion bound is $\lfloor 1/\rho_0\rfloor$ with an explicit $\rho_0$. It holds for every $m$ and needs no threshold.
* The written proof's excess sequence is replaced by $\sigma\mapsto(\sigma+\sigma_{\max})/2$ with $\sigma_{\max}=\min(\eta,\tau/2)$, requesting each new piece with excess $\sigma_{\max}/4$. This keeps every excess below $\sigma_{\max}$ however many attachments occur.
* Section 4 uses $r=2d$, $R=2$ and $\tau=\eta=\min(\varepsilon/2,1/(g+1))$. It deletes vertices of degree less than $d$, keeping at least $dM\ge M$ ordered adjacent pairs, so at least $\sqrt M$ vertices survive.

## Verification

```text
cd lean && lake build Conjectures.LinearChordFraction
'LinearChordFraction.linear_chord_fraction' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Each file also compiles with `lake env lean -DwarningAsError=true`. The modules contain no `sorry`, no custom axiom and no native computation. `attach` raises `maxHeartbeats` to `1000000` for elaboration time only.

[Lean source](../../lean/Conjectures/LinearChordFraction.lean)
