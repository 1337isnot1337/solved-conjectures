# Lean formalization of the classification of continuous rigid functions

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3774) with Claude Opus 5.6.

Both theorems of the [written proof](PROOF.md) are proved in Lean for every number $`n`$ of variables, together with the remarks of its Section 7 on small dimensions, on the rotation and on countable sets of factors. No published theorem is assumed.

[Main Lean file](../../lean/Conjectures/RigidFunctions.lean) · [Classification](../../lean/Conjectures/RigidFunctions/Classification.lean) · [Examples](../../lean/Conjectures/RigidFunctions/Examples.lean)

All names below are in the namespace `RigidFunctions`.

## Definitions

- `Euc n` is `EuclideanSpace ℝ (Fin n)`, the space $`\mathbb R^n`$ with the Euclidean norm.
- `graph f` is the graph of $`f`$ as a subset of the Euclidean product of the domain with $`\mathbb R`$.
- `GraphIsometric f g` says that there is a distance-preserving bijection between the two graphs, with distances measured in the surrounding Euclidean space. An isometry of the whole space is not assumed. `graphIsometric_iff_ambient` shows that one exists, so the definition agrees with the one of Balka and Elekes.
- `VerticallyRigidFor C f` says that the graph of $`cf`$ is isometric to the graph of $`f`$ for every $`c\in C`$. `HorizontallyRigidFor C f` says the same for the graph of $`x\mapsto f(cx)`$. By `vertically_rigid_ne_zero_iff`, vertical rigidity for all $`c\gt0`$ is the same as for all $`c\ne0`$.
- `FormOne n f`, `FormTwo n f` and `IsAffine n f` are the three entries of the list. In the first two an isometry `U` onto `Euc n` is applied first. Its domain is the Euclidean product $`\mathbb R\times\mathbb R^{n-1}`$ or $`\mathbb R\times(\mathbb R\times\mathbb R^{n-2})`$.

After the isometry, `FormOne` and `FormTwo` are the equations

```math
f(s,v)=\kappa+e^{ks}\,G(e^{sB}v),\qquad f(y,s,v)=\kappa+\beta y+e^{ks}\,G(e^{sB}v),
```

with $`k\ne0`$, a real matrix $`B`$ with $`B^{\mathsf T}=-B`$, the matrix exponential of Mathlib and a continuous function $`G`$. `FormTwo` includes $`n\ge2`$. For $`n=0`$ the number $`n-1`$ is $`0`$ in Lean. The isometry in `FormOne` does not exist then, so this form is empty. The theorems also hold for $`n=0`$, where every function is affine.

## Theorems

- **Theorem A** is `vertically_rigid_iff`. Let $`C\subset(0,\infty)`$ be uncountable. A continuous $`f:\mathbb R^n\to\mathbb R`$ is vertically rigid for $`C`$ if and only if it has form 1, has form 2 or is affine.
- `listed_vertically_rigid` says that every function in the list is vertically rigid for $`(0,\infty)`$.
- **Theorem B** is `horizontally_rigid_iff`. Let $`C\subset(0,\infty)`$ be uncountable. A continuous $`f:\mathbb R^n\to\mathbb R`$ is horizontally rigid for $`C`$ if and only if it is affine. `affine_horizontally_rigid` gives the easy direction for $`(0,\infty)`$.
- `vertically_rigid_all_iff` and `horizontally_rigid_all_iff` are the cases $`C=(0,\infty)`$.

**Lean excerpt**

```lean
theorem vertically_rigid_iff (n : ℕ) (f : Euc n → ℝ) (hf : Continuous f) (C : Set ℝ)
    (hCpos : C ⊆ Set.Ioi 0) (hC : ¬ C.Countable) :
    VerticallyRigidFor C f ↔ FormOne n f ∨ FormTwo n f ∨ IsAffine n f

theorem horizontally_rigid_iff (n : ℕ) (f : Euc n → ℝ) (hf : Continuous f) (C : Set ℝ)
    (hCpos : C ⊆ Set.Ioi 0) (hC : ¬ C.Countable) :
    HorizontallyRigidFor C f ↔ IsAffine n f
```

The remarks of Section 7 are these.

- `vertically_rigid_iff_of_le_two`: for $`n\le2`$ the list holds without the matrix $`B`$.
- `vertically_rigid_three_iff`: for $`n=3`$ the exponential in form 1 is the rotation by the angle $`\theta s`$, and there is no matrix in form 2.
- `screw_vertically_rigid` and `screw_not_flat`: the function $`e^s(v_1\cos s-v_2\sin s)`$ is vertically rigid for $`(0,\infty)`$ and has none of the listed forms without $`B`$, for any choice of the isometry.
- `waveOne_rigid_not_listed`: the function $`e^x(2+\sin2\pi x)`$ is vertically rigid for the set of all $`e^j`$ with $`j\in\mathbb Z`$ and is not in the list. `wave_not_rigid` shows that it is not vertically rigid for any uncountable set of positive factors.

## Differences from the written proof

The overall plan is the same: recession cone, splitting off the lines, finitely many positions of the vertical direction, a one-parameter group. Three steps are proved in another way.

- Proposition 3 on cones (`cone_product`) is proved with the dual cone. Only the Gaussian volume of the stretched dual cone is needed, which is an analytic function of the factor. Moments, invariant polynomials and orbits of compact groups are not used.
- The closed subgroup theorem is replaced by `exists_oneParameter`. It says that a closed submonoid of a finite-dimensional algebra contains a one-parameter group on which a given continuous multiplicative function is not constant, if this function takes uncountably many values on the elements that are invertible in the submonoid.
- In Theorem B the argument about the dimension of the image of the group is replaced by one about growth. If $`g`$ is not constant, then `horizontal_exponent` gives one number $`\delta\ne0`$ with $`a=r^\delta`$ for all similarities in question, where $`r`$ is the ratio and $`a`$ the vertical factor. The formula for $`a`$ in the written proof contradicts this on an uncountable set.

## Scope

Which countable sets $`C`$ suffice is left open in the written proof and is not treated here.
