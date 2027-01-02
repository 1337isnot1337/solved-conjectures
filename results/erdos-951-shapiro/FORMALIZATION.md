# Lean formalization of the totally real Shapiro bounds

**Status: partial.** The module `Erdos951Shapiro` proves several elementary and algebraic steps of the [uniform theorem](UNIFORM.md) and the [signed construction](SIGNED.md), every inequality checked by `constants()` in [the checker](check_uniform.py), and the final deduction of the main theorem from three ingredients. Those three ingredients are claims of the note itself. They are stated as Lean propositions and used as hypotheses, so the main theorem is not proved here. Their proofs rest on the prime ideal theorem, Mitsui's prime element theorem, lattice point counts in varying dimension and a sieve in number fields, and are not formalized. The eventual Shapiro question itself, `ShapiroEventual`, is stated but remains open. `IsShapiroSystem.finite_le` shows that the generator counts in it are finite.

[Lean source](../../lean/Conjectures/Erdos951Shapiro.lean) and its submodules [Constants](../../lean/Conjectures/Erdos951Shapiro/Constants.lean), [Selberg](../../lean/Conjectures/Erdos951Shapiro/Selberg.lean), [Signed](../../lean/Conjectures/Erdos951Shapiro/Signed.lean), [Box](../../lean/Conjectures/Erdos951Shapiro/Box.lean), [FixedField](../../lean/Conjectures/Erdos951Shapiro/FixedField.lean) and [Main](../../lean/Conjectures/Erdos951Shapiro/Main.lean). All declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

A totally real field is a Mathlib `NumberField` with `IsTotallyReal`. The first embedding is a ring homomorphism `σ₁` into the reals. In the main statements the field is a subfield `L` of the reals and `σ₁` is the inclusion. An algebraic integer `x` lies in `InBox σ₁ X x` when $`1\lt\sigma_1(x)\le X`$ and $`|\tau(x)|\le1`$ for every other real embedding `τ`. `InPosBox` also requires $`\tau(x)\gt0`$. For a finite family `s`, `MulIndependent s` is multiplicative independence in the field. `ProdSeparated σ₁ s` says that the products of the generators over two exponent vectors that differ on `s` are at least one apart, including the empty product. `BoxFamily`, `PosBoxFamily` and `SepBoxFamily` combine these, and their largest sizes are $`m_K(X)`$, $`m_K^+(X)`$ and $`m_K^{\rm sep}(X)`$. `primePi X` is $`\pi(\lfloor X\rfloor)`$. `IsGolden L` means that $`\phi\in L`$ and $`[L:\mathbb Q]=2`$, that is, $`L=\mathbb Q(\sqrt5)`$. `IsGolden.mem_iff` and `IsGolden.unique` check this definition.

## Proved results

**Statements paragraph (`Box`).** `separated_mulIndependent`: a separated family of generators above one is independent. `pos_mulIndependent_separated`: in the positive box, independence implies separation. The proof uses `prod_abs_eq_abs_norm`, which says that the product of $`|\tau(x)|`$ over the $`d`$ real embeddings is the absolute norm, and `card_realEmbeddings`, which says that there are $`d`$ real embeddings.

**Unit height inequality (`Box`).** `schinzel_unit` is Schinzel's bound for units. If $`u\ne\pm1`$ is a unit of a totally real field of degree $`d`$, then

```math
\sum_\tau \bigl|\log|\tau(u)|\bigr| \ge d\log\phi.
```

The Jensen step for the concave function $`\log(2\sinh t)`$ is `card_mul_log_gold_le_sum`. `unit_eq_pm_one_of_small` is the contrapositive used for the multiplicity bound.

**Degree bound (`Box`).** `box_degree_bound`: an element of the box forces $`4^{d-1}\le X^4`$, from the norm of $`x^2(1-x^2)`$.

**Fixed fields (`FixedField`).** `quadratic_unit_log_bound`: in a real quadratic field with no root of $`x^2=x+1`$, every unit with $`|\tau(u)|\ne1`$ has $`|\log|\tau(u)||\ge\log(1+\sqrt2)`$. This is the bound $`R\ge\log(1+\sqrt2)`$ for the fundamental unit. `integralI r` is the integral $`I_r`$ of the note. `integralI_one` gives $`I_1=(1-\log2)/2`$, and `integralI_le_chord` gives $`I_r\le(\log2)^r/(2(r+1)!)`$. `quadratic_proportions` proves $`1/2+I_1/(hR)\lt0.675`$ and $`1/2+I_1/(2hR)\lt0.588`$ for real numbers $`h\ge1`$ and $`R\ge\log(1+\sqrt2)`$. `quadratic_regulator_bound` proves the lower bound for Mathlib's regulator, and `quadratic_field_proportions` gives both proportions with the class number and regulator of every real quadratic field with no root of $`x^2=x+1`$. By `sq_ne_add_one_of_not_isGolden` these are the quadratic fields other than $`\mathbb Q(\sqrt5)`$. `higher_degree_proportions` proves $`I_r/(hR)\le1/6`$ and both proportion bounds for $`d\ge3`$. It takes the regulator bound $`R\ge(da/2)^r/r!`$ as an explicit hypothesis, because that geometry-of-numbers step is not formalized.

**Selberg square (`Selberg`).** A squarefree ideal is modelled by its finite set of prime ideal factors, each with a norm greater than one, and the test set is any divisor-closed family. The module proves:

- `selberg_quadratic_form`, the quadratic form identity.
- `selbergLambda_inversion`, `selbergLambda_empty`, `selbergLambda_abs_le` and `selbergLambda_main_form`: Selberg's weights satisfy $`\lambda_{\mathcal O}=1`$ and $`|\lambda_E|\le NE`$, and give main form $`1/G`$.
- `selberg_sieve_count`: the square bounds the sifted count.
- `selberg_upper_bound`: the sifted count is at most $`W/G`$ plus the relative error term.
- `harmonic_le_bigG`: $`G\ge\sum_{NI\le z}1/NI`$.

These are the algebraic identities that `check_uniform.py` tests on 30 instances.

**Signed construction (`Signed`).** `ZPhi` is $`\mathbb Z[\phi]`$ with its two real embeddings. `signed_products_separated` formalizes the section on separation of every product. Suppose the generators are prime elements in distinct prime ideals, exceed one and have conjugates of absolute value at most $`\sqrt{\phi/2}`$. Suppose also that each generator shifted by $`\pm\phi^{-1}`$ is divisible by a prime of an omitted set containing none of the generators. Then the products over any two distinct finitely supported exponent vectors are at least one apart. The note's construction satisfies these hypotheses, because the class number is one and the strip condition gives $`z_P\gt1`$. The lower strip bound is not needed. The class number is not formalized. Supporting lemmas are `unique_factorization`, `eq_delta_of_short` (the only short unit differences are $`\pm\phi^{-1}`$) and `abs_emb2_ne_half_gold`.

**Constants (`Constants`).** The module proves:

- `sharp_positive_coeff_bounds`: $`0.642\lt(1-\phi^{-2})/(2\log\phi)\lt0.643`$.
- `sharp_signed_coeff_bounds`: $`0.793\lt(1-\phi^{-1})/\log\phi\lt0.794`$.
- `signed_separated_coeff_bounds`: the separated coefficient lies strictly between $`0.713`$ and $`0.715`$.
- `quadratic_signed_bound` and `quadratic_positive_bound`: the quadratic bounds below $`0.675`$ and $`0.588`$.
- `two_log_two_lt`, `log_gold_gt` and `stirling_base_bound`: the remaining auxiliary inequalities.
- `two_sinh_log_gold`: $`2\sinh(\log\phi)=1`$.

## Conditional main theorem (`Main`)

`uniform_extremum_of_ingredients` derives six results. The first two are `PositiveExtremum` and `SignedExtremum`, the two asymptotics of the main display. The third is `SeparatedBounds`, the liminf and limsup bounds for separated families. The remaining three are `GoldenUniquelyMaximal` for positive, independent and separated families. The asymptotics are written without a supremum. For every $`\epsilon\gt0`$ and all large $`X`$, every family in every totally real field of degree at least two has at most $`(c+\epsilon)\pi(X)`$ elements, and some family has at least $`(c-\epsilon)\pi(X)`$. Its hypotheses are:

- `FixedFieldBounds`: the fixed-field limsup bounds $`0.675`$ and $`0.588`$ outside $`\mathbb Q(\sqrt5)`$.
- `GoldenFieldBounds`: the asymptotics in $`\mathbb Q(\sqrt5)`$, including a separated family attaining the signed separated coefficient.
- `FinitenessAssertion`: the finiteness assertion for every $`0\lt\epsilon\le1`$.

`small_of_large_degree` and `small_of_large_discr` derive $`m_K(X)=o(\pi(X))`$ as the degree or the discriminant tends to infinity from `FinitenessAssertion`.

## Not covered

- The prime ideal theorem, Mitsui's theorem in Kai's formulation, the count of prime elements in strips, the unit balancing, and the proofs of the three ingredients above.
- The lattice point bounds in varying dimension, the discriminant bound, the Selberg error analysis with Dedekind zeta bounds, the reciprocal mass lower bound, and the final appeal to Hermite's theorem.
- The regulator bound $`R\ge(da/2)^r/r!`$.
- The main theorem of the [signed note](SIGNED.md), that one infinite increasing sequence has all products separated and a counting function asymptotic to $`\sqrt{\phi/2}(1-\phi^{-1})\pi(X)/\log\phi`$. It is not stated in Lean. `GoldenFieldBounds` and `SeparatedBounds` only mention finite families that may depend on $`X`$. The class number of $`\mathbb Z[\phi]`$, its unit group, the normalized generator of each prime ideal, the existence of the omitted set and the density of the retained sequence are not formalized.
- The valuation rank argument, the volume computation behind $`I_r`$, the three-element norm inequality for the degree, and the multiplicity bound when the index $`j`$ differs.
- The finite computation at cutoff 3000 in `check_uniform.py`.
- The remark about degree one.
