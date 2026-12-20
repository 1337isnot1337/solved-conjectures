# Lean formalization of the quadratic odd-cycle bound

The Lean development proves the theorem of [PROOF.md](PROOF.md) in full. That theorem is an upper estimate, a partial result on Erdős Problem 609; it does not resolve the problem, whose true order of growth remains open. The final statement is `Erdos609ShortOddCycles.erdos609_short_odd_cycle`: for every $k\ge1$ and every finite vertex type with exactly $2^k+1$ elements, every colouring of the edges of the complete graph with colours `Fin k` has a colour class that contains a cycle of odd length at most $16384k^2$.

**Lean excerpt**

```lean
theorem erdos609_short_odd_cycle {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) (hk : 1 ≤ k)
    (hV : Fintype.card V = 2 ^ k + 1) (C : TopEdgeLabeling V (Fin k)) :
    ∃ i : Fin k, ∃ v : V, ∃ c : (C.labelGraph i).Walk v v,
      c.IsCycle ∧ Odd c.length ∧ c.length ≤ 16384 * k ^ 2
```

All definitions in the statement come from Mathlib. `TopEdgeLabeling V (Fin k)` is a function from the edge set of the complete graph on `V` to `Fin k`. `C.labelGraph i` is the simple graph whose edges have colour `i`. A cycle is a closed walk satisfying `SimpleGraph.Walk.IsCycle`. The theorem follows from the covering form `Erdos609ShortOddCycles.exists_short_odd_cycle_of_cover`. That form gives the same conclusion for any $k\ge1$ simple graphs on $2^k+1$ vertices that together cover every pair of distinct vertices.

`#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for both theorems.

## How the written proof is modelled

The development follows the four sections of the written proof. Hilbert spaces are replaced by coordinate spaces $\mathbb R^I$ with finite $I$, and operator norms by the quadratic bound `Bnd A r`, which means $\lVert Av\rVert^2\le r\lVert v\rVert^2$ for every $v$.

- **Section 1, dimension bound** (`Dimension.lean`, `Tensor.lean`): `card_le_of_factorization`. Each subspace $U_{ix}$ is the range of a symmetric idempotent matrix `P i x` whose trace is half the size of a fixed coordinate block `Ωs`. Tensor products are Kronecker products on `ι → I`. The partial trace bound and the comparison of $G$ with $L$ are carried out on quadratic forms. The final dimension count uses rank equals trace for idempotents. Under the hypotheses `hedge` (the edge identity $P_x\alpha_x^{\mathsf T}\beta_yP_y=P_xP_y$), `hα`, `hβ` and $\sum_i r_{ix}\le1/8$, it concludes `Fintype.card V ≤ 2 ^ Fintype.card ι`.
- **Section 2 and the choice of weights** (`Prob.lean`): `exists_levels`. The continuous weights with tail $t^{-1/2}$ are replaced by discrete weights $4^j$ with $0\le j\le k+1$ and $\Pr(\text{level}\ge j)=2^{-j}$. The probabilistic method becomes a finite weighted average. The exponential moment bound is `row_exp` ($\le 54$). The conclusion is $\sum_i Y_{ix}\le 60k$ for every vertex. This changes the constants, not the method.
- **Section 3, signed labels** (`Graph.lean`, `Labels.lean`): `PR G b x z` asserts a walk from $x$ to $z$ of parity $b$, and `pd G b x z` is the least such length. These are the double-cover distances $d_\pm(x,z)$. `pd_adj` proves that they change by exactly one along an edge. `exists_odd_cycle` extracts from an odd closed walk an odd `IsCycle` that is no longer than the walk. `pw_small` shows that one of the two distances exceeds $T=8192k^2$. `row_est` is the bound $R_{ix}\le 2Y_{ix}$.
- **Section 4, exact factorization** (`Clifford.lean`, `Cauchy.lean`, `Blocks.lean`, `Construction.lean`): `Gm j` are Jordan–Wigner matrices on $(\mathbb R^2)^{\otimes N}$, realized on functions `(Fin N → Bool) → ℝ`. `Proj u n` is the projection $(1+\Gamma(u)/n)/2$. `sq_sub_sq` is the scalar identity, and `uv_edge` is $u_x(z)+u_y(z)=\beta(f_+(x,z)f_-(y,z)+f_-(x,z)f_+(y,z))$. The integral over $[0,\infty)$ is replaced by a finite factorization $\beta/(n_x+n_y)=\sum_jB_j(x)B_j(y)$. This comes from positive semidefiniteness of the Cauchy matrix, which is proved with the same integral $`\int_0^\infty e^{-ct}\,dt=1/c`$ (`cauchy_factor_all`). `PP_edge` is the edge identity. `bnd_AA`, `bnd_BB` and `rr_eq` give the costs.
- **Constants** (`Consts.lean`, `Main.lean`): $p=1-1/(1024k)$, $q=p^2$, $\beta=(1-p^2)/p\le1/(480k)$ and $2^{k+1}4^{k+1}p^{2T}\le1/4$. Hence $\sum_ir_{ix}\le\beta\cdot60k\le1/8$, and Section 1 gives $2^k+1\le2^k$, a contradiction.

## Coverage

The formalization covers the complete theorem as stated in [PROOF.md](PROOF.md), with the same bound $16384k^2$. Internal constants differ from the written proof: the weight distribution is discrete, $\sum_iY_{ix}\le60k$ instead of $32k$, and $p$ is chosen so that $\beta\le1/(480k)$. Every step is proved in Lean. Nothing is assumed beyond Mathlib. The remark after the written proof about Shannon capacity is not part of the theorem and is not formalized.

## Lean source

- [Top-level module](../../lean/Conjectures/Erdos609ShortOddCycles.lean), which imports every file below and prints the axioms
- [Main theorem and assembly](../../lean/Conjectures/Erdos609ShortOddCycles/Main.lean)
- [Construction of the factorization](../../lean/Conjectures/Erdos609ShortOddCycles/Construction.lean)
- [Dimension bound](../../lean/Conjectures/Erdos609ShortOddCycles/Dimension.lean) and [Kronecker products](../../lean/Conjectures/Erdos609ShortOddCycles/Tensor.lean)
- [Weights](../../lean/Conjectures/Erdos609ShortOddCycles/Prob.lean)
- [Graph lemmas](../../lean/Conjectures/Erdos609ShortOddCycles/Graph.lean) and [signed labels](../../lean/Conjectures/Erdos609ShortOddCycles/Labels.lean)
- [Clifford matrices](../../lean/Conjectures/Erdos609ShortOddCycles/Clifford.lean), [Cauchy matrix](../../lean/Conjectures/Erdos609ShortOddCycles/Cauchy.lean), [block maps](../../lean/Conjectures/Erdos609ShortOddCycles/Blocks.lean) and [constants](../../lean/Conjectures/Erdos609ShortOddCycles/Consts.lean)

Check with `lake build Conjectures.Erdos609ShortOddCycles` from `lean/`.
