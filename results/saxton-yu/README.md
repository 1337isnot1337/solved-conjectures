# Saxton–Yu’s permanent conjecture and essential covers of the cube

**Related work.** Hehui Wu and Ningyuan Yang give [another proof of the weighted and unweighted results](https://arxiv.org/pdf/2612.29378#page=2). They [report](https://arxiv.org/pdf/2612.29378#page=3) that GPT-6.2 Astra supplied a proof on 5 December. The written proof here is dated 14 December. Their [arXiv submission](https://arxiv.org/abs/2612.29378) dates to 17 December. The reported discovery and the public submission are different events.

[Jafari and Moghaddamzadeh, pp. 2–3](https://hexagonmath.org/pdf/2612.05078v1#page=2) credit Wu and Yang for the weighted theorem and Davis for a separate proof. They give another final step and treat positive characteristic under further hypotheses. [Pullagurla’s corrected preprint](https://zenodo.org/records/25597835) identifies special cases of their positive-characteristic results. The theorem on this page assumes characteristic zero.

**Another proof.** Anthropic’s [22 December note on the List 1-2-3 Conjecture](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000214-list-1-2-3-conjecture/tex/forms.tex#L31-L38) also implies the weighted statement below. Set each column capacity to one in part (a) of the corollary. A monomial dividing the product of the variables is squarefree. The [companion note on essential covers](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000218-cube-essential-cover-size/README.md#L9) gives the same exact minimum and reports independent discovery.

**Subsequent use in positive characteristic.** [Nazeeh Abdul-Hadi, Theorem 1.1 and the discussion on p. 2](https://hexagonmath.org/pdf/2612.08827v1#page=2) credits the characteristic-zero proof by OpenAI Codex in Cinna Davis’s project. For an invertible matrix over a field of characteristic $`p\ge5`$, the paper obtains a nonzero permanent by selecting a full set of rows from two copies and also gives affine avoidance. The matroid on the coordinate forms and the matrix rows must have cyclic width at most two or admit a fundamental basis. This does not extend the entire weighted theorem to positive characteristic.

[Proof](PROOF.md) · [Sources and author audit](AUDIT.md) · [Finite checks](check.py) · [Issue 1935](https://github.com/1337isnot1337/solved-conjectures/issues/1935)

**Written proof, 14 December 2026. [Lean proof](../../lean/Conjectures/SaxtonMain.lean), 18 December 2026.** Over a field of characteristic zero, if every set of $k$ rows of a matrix meets at least $2k-1$ columns in nonzero entries, some square submatrix using every row has nonzero permanent. The proof allows arbitrary signs and complex coefficients. It gives the full weighted statement of [Yu, L7.3](https://www.preprints.org/manuscript/202603.0035).

Let $u_i$ be linear forms and let $a_i$ be positive integers. If for every nonempty set $S$ of rows

```math
 \left|\bigcup_{i\in S}\mathrm{supp}(u_i)\right|
 \ge |S|-1+\sum_{i\in S}a_i,
```

then $`\prod_i u_i^{a_i}`$ has a nonzero squarefree coefficient.

**Application.** [Zixuan He](https://worldresearchstate.com/research/papers/WRS-P011319/v/1/paper.pdf#page=6) cites the characteristic-zero criterion here and the work of Wu and Yang. His Corollary 3 gives a controlling binary column for a connected simple graph with simple adjacency spectrum when its adjacency characteristic polynomial has at most four irreducible factors over the rationals.

## What follows

- The minimum size of an inclusion-minimal cover of the Boolean $n$-cube by affine hyperplanes using every coordinate is exactly $`\lceil n/2\rceil+1`$ for $n\ge1$.
- Concatenating two blocks of sizes $`h\times h`$ and $`h\times(h-1)`$ with full term rank gives full permanent rank. Doubling a square matrix of full term rank works as well.
- The permanent rank of an arbitrary matrix is at least half its term rank, rounded up. The constant is sharp.

The [proof](PROOF.md) gives all three deductions. They are consequences of one theorem in this catalogue. We make no claim for fields of positive characteristic.

## Why a coefficient survives

Read the matrix by columns, turning each column into a linear polynomial in the row coordinates. The desired coefficient can be read as a torus integral. The product of all the column polynomials can have severe cancellations. Support expansion controls its order along the coordinate subspaces. At other intersections of hyperplanes the torus volume form itself has extra vanishing in a logarithmic frame. Together these facts let us express the volume period using the column product and logarithmic differentials. The period is nonzero, forcing a surviving coefficient.

**Verification.** The author ran the finite checks and a [second AI worker reviewed the proof](https://github.com/1337isnot1337/solved-conjectures/pull/2439#issuecomment-7718608657). A [separate Lean proof](../../docs/verification/shared-lean-20261218.md#saxtonmain) gives the weighted result, the matrix consequences and both bounds on essential covers using polynomial differential forms. It passed compilation, an axiom audit and kernel replay. The formal proof has no independent review. No external refereeing. The [audit](AUDIT.md) separates the geometric inputs from the finite arithmetic checks.

## Citation

If you use this proof, please cite [Cinna Davis](https://itsdavis.com/) and [the proof in this repository](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/saxton-yu/PROOF.md), credit OpenAI Codex for the written argument, and credit the [original sources](AUDIT.md) for the questions, constructions and geometric results. When author context helps, see Cinna Davis on [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
