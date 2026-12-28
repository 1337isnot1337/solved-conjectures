# Lean formalization of the answer to Fremlin's Problem 375Z

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3677) with Claude Opus 5.6.

The Lean development proves the theorem of the [written proof](PROOF.md), its lemma, both steps of part (b) and the stated consequences. It has no unproved hypotheses. The final statement is about $`L^0`$ of the regular open algebra of $`\mathbb R`$ in Fremlin's own definition, with the operations that he defines on it.

## Main theorem

**Lean excerpt**

```lean
theorem fremlin_375Z :
    ¬ ∀ T : FremlinL0 (RO ℝ) →ₗ[ℝ] FremlinL0 (RO ℝ),
      (∀ u, 0 ≤ u → 0 ≤ T u) → OrderClosed (range T)
```

In words: it is not true that every positive linear operator from $`L^0(\mathfrak G)`$ to itself has an order-closed range, where $`\mathfrak G`$ is the regular open algebra of $`\mathbb R`$.

The theorems `exists_operator_regularOpen` and `exists_operator_real` give an operator $`T`$ on $`L^0(\mathfrak G)`$ and on the space of functions on $`\mathbb R`$ with the Baire property modulo meager sets. In both cases `IsCounterexample T` holds. This is a structure with six properties:

- `nonneg`: $`T`$ is positive.
- `orderContinuous`: $`T`$ preserves the supremum of every upwards-directed set that has one. By `IsCounterexample.isGLB_image` it also preserves the infimum of every downwards-directed set that has one, so it is order-continuous in the sense of 313H(a).
- `exists_monotone_seq`: every $`g\ge0`$ is the supremum of a nondecreasing sequence in the range of $`T`$.
- `range_ne_univ`: the range is not the whole space.
- `not_seqOrderClosed`: the range is not sequentially order-closed. By `IsCounterexample.not_orderClosed` it is not order-closed.
- `eq_top`: the whole space is the only sequentially order-closed linear subspace that contains the range. An order-closed set is sequentially order-closed, so this also holds for order-closed subspaces.

## The operator on the circle

For a real number $`\alpha`$ the operator `rotSum α` is $`Tf=f+f\circ\varphi`$ on the circle $`\mathbb R/\mathbb Z`$, with $`\varphi(x)=x+\alpha`$. The theorem `isCounterexample_rotSum` proves the six properties for every irrational $`\alpha`$. The parts of the written theorem are

- `exists_monotone_seq` for part (a). The lemma in its proof is `exists_two_step`.
- `range_ne_univ` for part (b). Its two steps are `exists_unbounded_altSum` and `notMem_range_of_unbounded`.

## What the definitions model

- `OrderClosed` and `SeqOrderClosed` are the definitions 313D(a) and (b), for a subset of a partially ordered set.
- `L0 X` is the space of real functions on $`X`$ with the Baire property, where functions that agree on a comeager set are identified. It is a linear subspace of the germs of functions along the filter `residual X`. The order is $`f\le g`$ on a comeager set.
- `RO X` is the regular open algebra, as the Boolean algebra of the regular elements of the Heyting algebra of open sets. By `isRegular_iff` these are the open sets that are the interior of their closure.
- `FremlinL0 𝔄` is definition 364A: the functions $`\alpha\mapsto[\![u\gt\alpha]\!]`$ from $`\mathbb R`$ to $`\mathfrak A`$ that satisfy

```math
[\![u\gt\alpha]\!]=\sup_{\beta\gt\alpha}[\![u\gt\beta]\!],\qquad \inf_{\alpha}[\![u\gt\alpha]\!]=0,\qquad \sup_{\alpha}[\![u\gt\alpha]\!]=1 .
```

- The order of `FremlinL0 𝔄` is defined by $`[\![u\gt\alpha]\!]\subseteq[\![v\gt\alpha]\!]`$ for all $`\alpha`$, as in 364D. For the regular open algebra of a Baire space the linear structure is carried over from `L0 X`. The theorems `gt_add` and `gt_smul` prove that it satisfies Fremlin's formulas in 364D, which determine it:

```math
[\![u+v\gt\alpha]\!]=\sup_{q\in\mathbb Q}\,[\![u\gt q]\!]\cap[\![v\gt\alpha-q]\!],\qquad [\![\gamma u\gt\alpha]\!]=[\![u\gt\alpha/\gamma]\!]\quad(\gamma\gt0) .
```

## Cited facts that are proved here

- `toFremlin` is the identification of 364C for a Baire space $`X`$: an isomorphism of ordered sets from `L0 X` to `FremlinL0 (RO X)`. By `toFremlin_gt` the set $`[\![f\gt\alpha]\!]`$ differs from $`\{x:f(x)\gt\alpha\}`$ by a meager set. `toFremlinLinear` is the same map as a linear isomorphism.
- `existsUnique_ro`: in a Baire space every set with the Baire property differs from exactly one regular open set by a meager set.
- `regularOpenEquiv`: the regular open algebras of a space and of a dense open subspace are isomorphic.
- `isLUB_mk_iSup`: the supremum of a sequence that is bounded above in `L0 X` is represented by the pointwise supremum.

The density of the orbits of an irrational rotation, Tietze's extension theorem and Baire's theorem come from Mathlib.

## Differences from the written proof

- The written proof replaces $`\mathbb R`$ by the circle at the level of the regular open algebras. The Lean proof does this for the functions: `restrictEquiv` shows that `L0` does not change if a space is replaced by a dense open subspace. The embedding of the line is $`x\mapsto\arctan(x)/\pi`$, and its image is the circle without the point $`1/2`$. The map `regularOpenEquiv` is not used in the main theorem.
- In the lemma the sum for $`h+h\circ\varphi`$ is evaluated as a telescoping sum. Only $`V\cap\varphi^n(V)=\emptyset`$ is needed, not the disjointness of all the sets $`\varphi^j(V)`$.

## Scope

The remark on exercise 375Yd and Kwapień’s theorem, which concern measure algebras, is background and is not formalized. The multiplication of $`L^0`$ is not defined, because the problem does not use it.

## Source

- [Main theorem and transfer to the line](../../lean/Conjectures/PositiveOperatorRange.lean)
- [Order-closed sets, the function space and Baire category](../../lean/Conjectures/PositiveOperatorRange/Basic.lean)
- [The operator on the circle](../../lean/Conjectures/PositiveOperatorRange/Circle.lean)
- [Regular open algebras and Fremlin's definition](../../lean/Conjectures/PositiveOperatorRange/RegularOpen.lean)

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
