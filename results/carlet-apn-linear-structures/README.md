# Carlet's question about APN maps

[Full proof](PROOF.md) · [Sources and review](REVIEW.md) · [Exact checks](check.py) · [Issue 1618](https://github.com/1337isnot1337/solved-conjectures/issues/1618)

Consider a map $`F:\mathbb F_2^n\to\mathbb F_2^n`$ for which every equation $`F(x+a)+F(x)=b`$ with $`a\ne0`$ has at most two solutions. Such maps are called almost perfect nonlinear (APN). Form a table $`\gamma_F`$ with a one at each attainable pair $`(a,b)`$ with $`a\ne0`$, and zero elsewhere.

[Carlet's Open problem 1](https://opencryptology.org/2020/1587/versions/20240114T061314Z.pdf#page=13) asks whether a nonzero translation can preserve this table or swap its zeros and ones. **This happens exactly in dimension two**, where there is a unique nonzero preserving shift. In particular there is no such shift for any APN map in dimension at least three.

The first argument works more generally. A binary Sidon set is a collection of vectors whose sums of two distinct members never repeat. If its size is a positive multiple of eight, the set of those sums has no nonzero translation period. An APN graph is such a Sidon set for $`n\ge3`$.

The proof also gives two quantitative results, with $`N=2^n`$.

* For $`n\ge3`$ every nonzero translation changes at least $`4N`$ entries. The cube map over the eight-element field attains this bound.
* For even $`n=2m\ge4`$ the nonzero masks of non-bent components affinely span all of $`\mathbb F_2^n`$. At most $`N-2^m-m`$ masks give bent components, with equality for the cube map in dimension four. This rules out attaining the [general bound for vectorial functions](https://doi.org/10.1109/TIT.2017.2749421) in this APN range.

The statements concern differential support and bent components. The [degree and single-point-change conjectures](https://github.com/1337isnot1337/solved-conjectures/issues/1613) remain open.

**Verification.** Self-checked written proof with exact finite tests. No independent referee. The proof of the general results uses no search.

**Lean status:** full. [Lean modules](../../lean/Conjectures/CarletAPNLinearStructures.lean) prove all three theorems in every dimension, with the equality cases for the cube maps on $\mathbb F_8$ and $\mathbb F_{16}$. [Formalization scope](FORMALIZATION.md).
