# Saxton–Yu’s permanent conjecture and essential covers of the cube

[Proof](PROOF.md) · [Sources and author audit](AUDIT.md) · [Finite checks](check.py) · [Issue 1935](https://github.com/1337isnot1337/solved-conjectures/issues/1935)

**Written proof, 14 December 2026.** Over a field of characteristic zero, if every set of $k$ rows of a matrix meets at least $2k-1$ columns in nonzero entries, some square submatrix using every row has nonzero permanent. The proof allows arbitrary signs and complex coefficients. It gives the full weighted statement of [Yu, L7.3](https://www.preprints.org/manuscript/202603.0035).

Let $u_i$ be linear forms and let $a_i$ be positive integers. If for every nonempty set $S$ of rows

```math
 \left|\bigcup_{i\in S}\mathrm{supp}(u_i)\right|
 \ge |S|-1+\sum_{i\in S}a_i,
```

then $`\prod_i u_i^{a_i}`$ has a nonzero squarefree coefficient.

**Subsequent use in positive characteristic.** [Nazeeh Abdul-Hadi, Theorem 1.1 and the discussion on p. 2](https://hexagonmath.org/pdf/2612.08827v1#page=2) credits the characteristic-zero proof by OpenAI Codex in Cinna Davis’s project. For an invertible matrix over a field of characteristic $`p\ge5`$, the paper obtains a nonzero permanent by selecting a full set of rows from two copies and also gives affine avoidance. The matroid on the coordinate forms and the matrix rows must have cyclic width at most two or admit a fundamental basis. This does not extend the entire weighted theorem to positive characteristic.

## What follows

- The minimum size of an inclusion-minimal cover of the Boolean $n$-cube by affine hyperplanes using every coordinate is exactly $`\lceil n/2\rceil+1`$ for $n\ge1$.
- Concatenating two blocks of sizes $`h\times h`$ and $`h\times(h-1)`$ with full term rank gives full permanent rank. Doubling a square matrix of full term rank works as well.
- The permanent rank of an arbitrary matrix is at least half its term rank, rounded up. The constant is sharp.

The [proof](PROOF.md) gives all three deductions. They are consequences of one theorem in this catalogue. We make no claim for fields of positive characteristic.

## Why a coefficient survives

Read the matrix by columns, turning each column into a linear polynomial in the row coordinates. The desired coefficient can be read as a torus integral. The product of all the column polynomials can have severe cancellations. Support expansion controls its order along the coordinate subspaces. At other intersections of hyperplanes the torus volume form itself has extra vanishing in a logarithmic frame. Together these facts let us express the volume period using the column product and logarithmic differentials. The period is nonzero, forcing a surviving coefficient.

**Verification.** Author checks only, with no independent mathematical review, external refereeing or Lean verification. The [audit](AUDIT.md) separates the geometric inputs from the finite arithmetic checks.

## Citation

If you use this proof, please cite [Cinna Davis](https://itsdavis.com/) and [the proof in this repository](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/saxton-yu/PROOF.md), credit OpenAI Codex for the written argument, and credit the [original sources](AUDIT.md) for the questions, constructions and geometric results. When author context helps, see Cinna Davis on [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
