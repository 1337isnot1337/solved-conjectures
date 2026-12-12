# Goreinov–Tyrtyshnikov–Zamarashkin for graph spaces and fixed lifts

**Partial results on [the real GTZ conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/1555).** Every finite connected graph with positive edge weights $w$ and nonnegative edge masses $t$ summing to one has a spanning tree $T$ satisfying

```math
L_T(w)\succeq L_G(tw).
```

In particular, on an $m$-edge graph some tree retains at least $`1/m`$ of the graph's quadratic form in every direction, with its original weights. Cycles attain the bound. Allowing the tree weights to change gives a relative condition number below $`34(n-1)`$ on $n$ vertices. The linear order is optimal.

- [Spanning tree theorem](graphs.md) gives a periodic potential whose minimum selects a coordinate basis on the circulation space. The transpose inequality gives the tree.
- [Power inequality for blocking pairs](powers.md) bounds moments of mixtures of generators. For complementary real affine spaces with the stated independent minors, the product inequality is strict in every dimension.
- [Selection for fixed lifts](application.md) uses the strict margin to replace each parent row by a group of rows involving additional variables. It requires small individual group masses.
- [Source and proof audit](audit.md) records prior results, scope and verification. [Exact examples](check_examples.py) run with standard Python.

## Which part of GTZ this proves

[Goreinov, Tyrtyshnikov and Zamarashkin](https://doi.org/10.1016/S0024-3795(96)00301-1) ask whether every $`N\times r`$ real matrix with orthonormal columns has an $`r\times r`$ row submatrix with least singular value at least $`1/\sqrt N`$. Equivalently for its column space $W$, one wants $r$ coordinates $I$ such that

```math
\sum_{i\in I} f_i^2\ge\frac1N\sum_{i=1}^N f_i^2
\qquad(f\in W).
```

In the weighted formulation replace $`1/N`$ in each summand by a mass $`t_i\gt0`$ with $`\sum_i t_i=1`$. Equivalently, for a spanning list of columns $g_i$ of rank $r$, take $`f_i=g_i^T x`$ and seek a basis $I$ with $`\sum_{i\in I}g_i g_i^T\succeq\sum_i t_i g_i g_i^T`$. The two problems are equivalent when quantified over all sizes. For rational masses repeat each coordinate in proportion to its mass and take an orthonormal basis of the expanded space. A successful set uses distinct original indices because it separates points and has size $r$. For real masses take limits using a constant subsequence of sets.

The graph proof covers every cut or cycle space after arbitrary nonzero scaling of its coordinates. The lift proof gives a different family in unbounded dimensions. The general real problem remains open here. The [sharp equal-row-norm six-by-three result](https://github.com/1337isnot1337/solved-conjectures/pull/1586) concerns a different restriction.

**Verification.** Written proofs with author checks. No independent review and no Lean formalization. The finite examples illustrate the arguments.
