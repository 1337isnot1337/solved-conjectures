# Sharp Fourier rank for plateaued spectra and the dimension of bent families

How large can an affine space of bent Boolean functions on $`2m`$ variables be? The maximum dimension is **$`2^{m+1}-1`$** for every positive integer $`m`$. This answers [Carlet's Open problem 3](https://opencryptology.org/2020/1587/versions/20240114T061314Z.pdf#page=13). For example, on six variables the maximum is 15, so the largest such space has 32,768 members.

The [proof](PROOF.md) also answers the plateaued case of a [question of Khalyavin, Lobanov and Tarannikov](https://m.mathnet.ru/links/ffa4766f2d6d9df1663916bc79c2b781/semr755.pdf#page=10). For a Boolean sign with $`4^m`$ nonzero Fourier coefficients all of the same magnitude, the maximum affine dimension of the support is **$`2^{m+1}-2`$**. The maximum linear dimension is one greater. The recursive example in their question achieves the affine maximum.

## A single inequality

Normalize Fourier coefficients by taking averages. If $`Q`$ is a power of two clearing their denominators, write $`M`$ for the largest absolute value after multiplication by $`Q`$. For every Boolean sign,

```math
\dim\mathop{\mathrm{aff}}(\mathop{\mathrm{supp}}\widehat f)+M\le 2Q-1.
```

The proof aligns pairs of Fourier coefficients by restriction. If every such restriction gains a translation symmetry, a directed graph records how the symmetries move the remaining frequencies. Its terminal components give disjoint affine subsets of the input space. On these sets the proof constructs an auxiliary sign with half the denominator and applies induction.

For the bent problem, adjoining affine functions preserves bentness and makes point evaluations distinct. The signs of the Walsh sums at zero, as the member of the family varies, then form a plateaued sign with these evaluations as its support. Their span recovers the dimension of the family.

## Verification and scope

**Self-checked written proof.** No independent review has been performed. See the [audit](REVIEW.md) and [issue 1644](https://github.com/1337isnot1337/solved-conjectures/issues/1644). The exact rank bound in terms of support size alone for unequal Fourier magnitudes and the problem about bent components of APN functions are outside the conclusion.

**Lean status:** full. The [Lean modules](../../lean/Conjectures/PlateauedFourierRank.lean) prove the sharp inequality, the plateaued and bent dimension bounds and both sharpness constructions. [Formalization scope](FORMALIZATION.md).

Run [the finite checks](check.py) with Python 3.12 and assertions enabled.

```sh
python3 -B check.py
```

These checks cover small Boolean signs, the component and rank calculations, two recursive constructions and all members of the displayed bent families through six variables. The proof is independent of these computations.
