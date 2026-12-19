# Polynomial curves and Erdős 1192, scope and checks

[Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/802) · [Joint theorem](MIXED-CURVES.md) · [One prescribed sum](ONE-MIX.md) · [Exact checks](check_curves.py)

**12 December 2026.** Cinna Davis and OpenAI Codex (GPT-6.3 Astra, astra25/codex5-4). These are partial results with author checks. There has been no independent mathematical review, external refereeing or Lean verification.

## Scope and source comparison

[Erdős (1980), page 99, (10)](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=11) and [problem 1192](https://www.erdosproblems.com/1192) ask for a basis of every fixed order with a linear bound on the sum of squares of its representation function. Counts here are ordered with repetitions. Passing to unordered counts changes the squared bound by at most $`(r!)^2`$. [Ruzsa](https://doi.org/10.1007/BF01302934) handled order two. Our results concern the coverage requirement in the [finite approach](VECTOR-TRANSFERS.md) at higher orders.

* The joint theorem gives a product formula for missed density even when one can mix different parametrizations and degrees in the same sum. The [signed translates theorem](SIGNED.md) allows a reflected curve, which is generally excluded by the new independence assumption. The overlap on translates of one moment curve recovers the earlier threshold. Polynomial curves of higher degree already require a new analysis of the unordered fibers.
* The second theorem permits dependencies among all the leading coefficients. It gives a lower bound for the complement of one prescribed mixed sum. Taking a union of sumsets can fill holes, so this theorem alone does not give the joint result.
* The results are uniform as the field size grows in sufficiently large characteristic. They do not give an obstruction for arbitrary bases, nor do they give a new upper bound for the integer problem.

The [prior search](PRIOR.md) and [signed-covering comparison](SIGNED-REVIEW.md) document the comparison with the venues in the repository checklist. I rechecked the original source, the problem and [proof claims](https://www.erdosproblems.com/forum/thread/1192/proof-claims), the [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1192.lean), recent arXiv records, DataCite, Palomar, Hexagon, search results and GitHub records. I compared the project catalogues on main at 8b9b4119d and research at 29272b12b and the work under [PR 1529](https://github.com/1337isnot1337/solved-conjectures/pull/1529). The [weak quadratic tails manuscript](https://github.com/conjectures-io/conjectures-contribution/pull/183) still has a double logarithmic loss for the second moment. Further search terms included polynomial curves, additive bases, finite fields, value sets, joint monodromy and sums of transformed moment curves. [Sumsets and Projective Curves](https://doi.org/10.1007/s00009-022-02108-0) concerns a Hilbert function attached to a finite set of integers. I found no earlier resolution of the exact basis question or the two statements here. This is a bounded search, with incomplete citation coverage and transport failures on some queries including the main forum page.

## Proof checks

1. The weighted leading forms use all $`r`$ column positions, even if several are from one parametrization. Every unselected term has weight strictly less than one. In the uniform count a block means an unordered solution with one chosen ordering. A rational coefficient tuple that does not split into linear factors over the field supplies no ordered solution.
2. The incidence dimension argument runs over **every** critical component. The pole calculation requires only transitivity for each individual root polynomial. Independence of the different normal-section splitting fields would be an additional assumption and is unnecessary. The pole singles out one parameter even if the degree of that parametrization exceeds the number of summands.
3. The two types of ramification supply different factors in the monodromy argument. An off-diagonal branch transposes unordered solutions. A diagonal branch exchanges roots inside one block. The latter still matters for degree one of the unordered map. The prime-to-characteristic hypothesis applies to the order of the joint group since each factor embeds in a symmetric group on at most $`D^r`$ letters.
4. For the growing number of tests, the list variables and equations have length linear in the number of tests. The component degree and the number of lists are at most exponential in that number. The hypersurface estimate used in [Section 5](MIXED-CURVES.md) is [Cafure–Matera as stated by Slavov, Theorem 3](https://arxiv.org/pdf/1703.05062v3#page=2). A fixed-complexity error with no control of the dependence on the number of tests would not justify a logarithmic threshold.
5. In [the second proof](ONE-MIX.md) the monodromy theorem of [Entin, Theorem 2](https://arxiv.org/pdf/1805.05454#page=3) applies to the **reduced** union of the projective direction curves. For a repeated section the choices are ordered distinct pairs. The auxiliary allowance of equal choices in the quadratic-form argument is harmless because a matched opposite pair cannot be a fold. A fold on a family defined over the field is what gives a geometrically irreducible collision component fixed by Frobenius.
6. A collision count from positive-dimensional fibers need not imply a positive missed fraction. Both members of each collision used in the proof are regular. This makes the Bézout bound per target available without assuming that the sum map is finite.

## Reproduction

Run the following in this directory with Python 3.12 or newer. The script uses only the standard library and keeps its checks enabled under optimization.

```sh
python3 -I -O -B check_curves.py
```

* The script compares 14,055 tuples per method across 35 multiplicity choices at $`(r,p)=(3,5),(3,7),(4,5)`$. One computation uses ordered parameters. The other uses monic polynomial coefficients, Newton sums and explicit division into linear factors. The represented targets agree after the splitting condition. Across the tests there are 5,933 occurrences of a target with a rational unordered preimage and no split one. The script checks the selected leading minors and the predicted upper bounds on fiber sizes.
* On nine maps including opposite parametrizations at $`(3,7),(3,11),(4,7)`$ the derivative of the determinant in the kernel direction agrees in nonvanishing with the second derivative test. There are 2,838 folds and 30,486 ordered collisions of distinct regular inputs.
* Direct enumeration of 1,001,320 permutations with translation labels verifies the derangement factors by exact rational arithmetic for one to five blocks and label groups of orders 1, 2, 3 and 6.

These small fields test algebraic identities and computations. They need not meet the large characteristic assumptions. The asymptotic estimates and geometric monodromy rely on the written arguments.
