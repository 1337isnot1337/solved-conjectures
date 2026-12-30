# Lean formalization of the minimal bases at consecutive orders

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3928) with Claude Sonnet 5.6.

The target is the [theorem of this result](README.md). Lean proves it for every $`h\ge5`$ with no extra hypothesis. The case $`h=4`$ assumes one published lemma, Lemma 5.2 of [Pilatte, arXiv 2303.09659v3](https://arxiv.org/pdf/2303.09659v3), which is not proved in Lean. The formalization is therefore partial.

[Lean source](../../lean/Conjectures/ErdosNathansonSimultaneousOrders.lean) with its [modules](../../lean/Conjectures/ErdosNathansonSimultaneousOrders/). All names below are in the namespace `ErdosNathansonSimultaneousOrders`.

## Main statements

| Lean theorem | Statement | Assumption |
|---|---|---|
| `exists_basis_of_five_le` | for all $`h\ge5`$ and $`\varepsilon\gt0`$ some set satisfies `Conclusions h ε` | none |
| `exists_basis_four_of_pilatte` | for all $`\varepsilon\gt0`$ some set satisfies `Conclusions 4 ε` | `PilatteEquidistribution` |
| `exists_basis_of_pilatte` | for all $`h\ge4`$ and $`\varepsilon\gt0`$ some set satisfies `Conclusions h ε` | `PilatteEquidistribution` |
| `exists_deletion_order_of_five_le` | for $`h\ge5`$ there is a set of least order $`h`$ whose single deletions all have least order $`h+2`$ | none |
| `exists_deletion_order_four_of_pilatte` | the same for $`h=4`$, with deleted order $`6`$ | `PilatteEquidistribution` |

**Lean excerpt**

```lean
theorem exists_basis_of_five_le (h : ℕ) (hh : 5 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set ℕ, Conclusions h ε A

theorem exists_basis_of_pilatte (hP : PilatteEquidistribution) (h : ℕ) (hh : 4 ≤ h) {ε : ℝ}
    (hε : 0 < ε) : ∃ A : Set ℕ, Conclusions h ε A
```

## What the definitions say

`SumRep A j n` says that $`n`$ is a sum of exactly $`j`$ elements of `A` with repetitions allowed, and `DSumRep A j n` asks for distinct elements. `Basis A j` says that every large integer satisfies `SumRep A j`. `LeastOrder A j` says that `Basis A j` holds and fails for every smaller order. `Sidon A` says that $`a+b=c+d`$ in `A` forces $`\{a,b\}=\{c,d\}`$ with multiplicities.

The fields of `Conclusions h ε A` are the following.

| Field | Meaning |
|---|---|
| `zero_mem` | $`0\in A`$ |
| `leastOrder`, `basis_succ` | $`A`$ has least order $`h`$ and is also a basis of order $`h+1`$ |
| `minimal`, `minimal_succ` | deleting any one element destroys the basis at order $`h`$ and at order $`h+1`$ |
| `distinct` | large integers are sums of $`h`$ distinct elements |
| `deletion` | every nonempty finite deletion leaves least order exactly $`h+2`$ |
| `deletion_distinct` | after such a deletion large integers are sums of $`h+2`$ distinct elements |
| `sidon` | $`A`$ is Sidon |
| `growth` | some $`C`$ has $`\lvert A\cap[0,X]\rvert\le CX^{1/(h-1)+\varepsilon}`$ for all $`X\ge1`$ |
| `density` | the number of sums of $`h-1`$ elements in $`[0,n]`$ divided by $`n`$ has lower limit $`0`$ |

## The assumed lemma

`PilatteEquidistribution` says the following. For every $`0\lt\theta\lt1`$ there is a constant $`C`$ such that for every finite field with $`Q`$ elements, every $`d\ge1`$, every squarefree monic polynomial $`G`$ with $`2\le\deg G\le3\theta d`$ and every unit $`a`$ modulo $`G`$,

```math
\left\lvert N-\frac{\binom{\lvert P_d\rvert}{3}}{\varphi(G)}\right\rvert\le e^{Cd}\,Q^{(3d-\deg G)/2}.
```

Here $`P_d`$ is the set of monic irreducible polynomials of degree $`d`$, $`N`$ counts the sets of three members of $`P_d`$ with product $`a`$ modulo $`G`$, and $`\varphi(G)`$ is the number of units modulo $`G`$. The paper writes the sum over distinct $`f_1,f_2,f_3`$. It is read as running over unordered triples, as the main term requires. The paper derives the lemma from an equidistribution theorem of Sawin. The Lean hypothesis asks for one constant over all finite fields, which is more than is used: the proof applies it only to prime fields of large order.

## Coverage of the written pages

| Page | Lean | Notes |
|---|---|---|
| [construction.md](construction.md) | `exists_step`, `exists_basis_of_sparse`, `conclusions_of_sparse` | the last one translates the minimum to zero and derives all conclusions |
| [stage.md](stage.md) | `stage` | conclusions are collected in `StageOut` |
| [thinning.md](thinning.md) | `thinning` | unconditional |
| [sets.md](sets.md) | `Sparse`, `exists_sparse_four`, `exists_sparse_three_of_pilatte` | the second assumes the lemma above |
| [reservoir.md](reservoir.md) | `reservoir_lemma` | unconditional, for $`w\ge4`$ |
| [pilatte.md](pilatte.md) | modules `PilatteDigits` to `PilatteSparse` | assumes Lemma 5.2 only |

Pilatte's Lemmas 3.1 (for p = 103), 3.4, 4.1, 5.1 and 5.3, as far as the construction uses them, are proved in Lean, as is the lower bound for the number of irreducible polynomials.

## Where the Lean proof differs from the written one

The statements used by the main theorem are the same. The following steps are argued differently.

* In the reservoir lemma the disjoint representations come from independent blocks of intervals. Second moments are handled with the Cauchy–Schwarz inequality.
* In the stage lemma the new labels are chosen by counting the values that violate a test, not by random sampling.
* In the thinning lemma a fixed proportion of representations survives, with a different constant.
* The digit set of Pilatte's Lemma 3.1 is explicit, with $`p=103`$. The field size is a prime.
* For $`w=3`$ the random digits and the random thinning are merged into one random value for each polynomial. The growth bound follows from one convergent expectation. The intermediate bound for the set before thinning is not stated.
* Two triples sharing a polynomial coincide, so no factor of six is lost in making them disjoint.

## Not covered

* Lemma 5.2 of Pilatte, and with it an unconditional proof of the case $`h=4`$.
* The quantities $`N(h)`$, $`I(h)`$ and $`S(h)`$ of Grekos are not defined. The two `exists_deletion_order` theorems give the sets behind the inequality on the landing page.
* The remarks about other authors' results, including the earlier answer to the general existence question and the impossibility of the pair $`2,3`$.
* The finite cross-checks of [check.py](check.py), which the proof does not use.
