# Proof audit and finite tests

[Affine obstruction](README.md) · [Classification](classification.md) · [Sources](sources.md) · [Verifier](verify.py)

These are author checks. There is no independent review of the new results. Part of them is Lean-verified; see the [formalization scope](FORMALIZATION.md).

## Proof audit

* **Lifting rectangles.** For fixed rows and columns a layer works exactly when the four adjusted scalar values have alternating sum zero. Two layers must have the same scalar differences. This explains why the annihilator of the entire span of coefficient differences is needed. Three distinct coefficients span at most an affine plane, even when one repeats. For two-dimensional coefficient space a plane would no longer have a nonzero annihilator.
* **Latin square.** The bound on a row difference uses distinct offset differences in the base field. Agreement in a single column forces agreement in every column before the bound is invoked. The same argument applies to rows. Normalizing the zero-symbol permutation changes only the names of columns.
* **Commutators.** The reflection identity initially gives a family of permutations, with no closure under multiplication assumed. The product of two generators in the odd case need not be the generator at the sum of their labels. The proof first shows centrality of the commutators, then uses the central orbit and finally finds a sufficiently large commuting set for one generator. In the even case the group order follows from the transitive and free action.
* **First and second differences.** Two columns alone show that an entire affine line has constant first difference. The reverse implication uses the upper bound on the fiber size. In (9) every cancellation acts on the function, so further commuting differences can be applied to either side. The argument with a scalar different from zero and one requires a separate proof at field order two.
* **Linear structures.** The preliminary symbol group has only its prime-field structure. The exterior-square argument uses an additive map on the exterior square over the larger field. Moving scalars between the arguments is justified by (9). In dimension three the fact that every bivector is decomposable is essential to injectivity.
* **Converse.** The difference coset omits zero by bijectivity, so evaluation on the direction is always nonzero. The two cases in (10) exclude a box for different reasons. In the independent case the span has no nonzero annihilator. In the collinear case the scalar alternating sum cannot vanish.

## Four-part proof audit

* **The initial graph bound.** Every compatible coset permits its own choice of left scalars. A four-cycle uses two distinct vertices on each right side. For a repeated projected row or column the scalar equation would force the same vertex. Counting all edges over all compatible cosets therefore does not assume common scalar choices.
* **Arbitrary distributions.** The first use of the edge bound for the entire space requires only that the cosets partition it. A proper compatible hyperplane might initially contain very few entries. The variance argument in [Step 2](paired.md) proves that there are too few such hyperplanes to permit a repeated entry within any row or column. The tightest numeric comparison in (11) occurs at $q=2,d=6$, where $1/\sqrt2+1/32$ is less than $37/50$. The final count there is $62>60$.
* **The output groups.** They are binary spaces. Moving a scalar across the inputs of a polarization uses (9). The passage to alternating forms over the larger field uses the trace pairing, with no assumption of linearity over that field on either output group.
* **The rank-seven choice.** Fixing a right character fixes the symplectic form on a quotient and hence its dual form on $T$ independently of the eventual mixed difference $c$. For each nonzero binary functional on the left, the radical is a single line. Restricting those forms to $T$ is injective as a map of the set of forms. At most $q-1$ lines can have a proportional restriction. The next count excludes the radicals of all nonzero scalar comparisons. It uses both the nondegeneracy of the restrictions for the chosen line and the strict inequality $(q-1)^2q^4\lt q^6$.
* **The scalar offsets.** The right character argument sums over just the compatible affine hyperplane. Its translate depends on the left offset. The sum of squares is the same on every translate. The bound on common columns works for every right offset because there are just $q$ scalar differences.
* **Geometric scope.** In [the extension-degree criterion](skew.md) the all-directions condition is automatic for powers. The binary even-degree exclusion uses the four-element subfield and applies only to power permutations.

## Finite examples

From the directory containing this page, run

```sh
python3 -I -O -B verify.py
```

The verifier uses three finite comparisons.

1. The even example uses Menezes’s construction at base-field order two, with the cubic field represented modulo $x^3+x+1$. For each of the 784 rectangles it tries all 16 assignments of the two row and two column scalar labels. For each assignment it tries every first vector, computes the required first scalar, and rejects two compatible first vectors. The 16 assignments yield eight distinct scalar arrays since simultaneous complementation preserves all four entries. There are 112 rectangles with no compatible arrays and 672 with all eight compatible.
2. At order three a noncommutative group of permutations on 27 points tests the reflection and commutation steps. The program checks 19,683 instances of reflection, finds commuting sets of sizes 9 and 27 for the nonzero labels, and verifies the forced equal row differences. This example obeys reflection but admits no offset.
3. The verifier compares all 5,040 permutations fixing zero on three bits against the list obtained from all 512 additive corrections to the quadratic map. Exactly eight corrections give permutations. For each it checks (7) on all 784 rectangles. Applying all invertible binary output maps produces exactly the 1,344 permutations passing the line-fiber test.

From the same directory, for the [four-part witness](witness.py) run

```sh
python3 -I -O -B witness.py
```

This test uses the seventh-degree extension of the field of order four. It checks the field cycle and fifth power permutation, constructs a left rectangle and partitions the 16,384 right symbols into 64 four-space cosets. In each of four hyperplanes one coset has squared character sum 4,096 and the other fifteen have zero. The largest count of common columns for the exceptional coset is 28 in every case, exceeding the permitted four. The test selects two columns with the same adjusted scalar difference and checks all sixteen corners separately for each hyperplane. The right offset is the relative trace of the product. The four choices of left offset put the four different field values in corner 11 and zero in the other three corners.

These finite calculations do not replace any step of the general proofs.
