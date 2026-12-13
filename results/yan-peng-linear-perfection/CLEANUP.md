# Removing primary slots

[Step lemma](STEP.md) · [Primary process](PRIMARY.md) · [Certificates](LOADS.md) · [Next step](REPLACEMENTS.md)

Here we prune all the sampled slots at once. The proof uses only local probability estimates **before** pruning. In particular, it does not condition a draw on survival through the pruning.

## 1. Quantities needed for replacement

A deleted slot will receive a new independent uniform choice in the probability space for the final local lemma. Call it free. The other slots are old. We require the following estimates with $`\epsilon=s^{-20r}`$.

* Each color is offered at at most $`\epsilon D`$ free slots.
* For each position $`v`$, sum the probabilities of marks involving it and at least one free slot at a **different** position. The probability refers to uniform replacement at all free slots and the actual retained values elsewhere. This sum must be at most $`\epsilon`$.
* For each free slot $`a`$, sum the probabilities of marks through $`a`$ having no other free slot. This sum must be at most $`s^{4r}`$. Their subfamily of pairs of different marks through $`a`$ in the same block must have sum of joint probabilities at most $`\epsilon`$. In counting a pair we require different slot sets, since two different marks on identical slots cannot occur simultaneously.

We also require the capacity and certificate conditions of Section 3 below.

For the first two estimates it is convenient to define a family of sums before knowing which slots will be deleted. A term has a **contact** $`c`$, a set $`S`$ of primary slots disjoint from $`c`$, and a nonnegative coefficient $`g`$ depending on their values.

* For a color use every slot offering it as a contact, with $`S`$ empty and $`g=1/D`$.
* For a position $`v`$ use every selection of $`k`$ positions of a block containing $`v`$ in the selection, and a slot at each of them. Designate a contact at a position different from $`v`$, and choose any subset $`S`$ of the other slots. Use for $`g`$ the conditional probability of a mark with these positions and slots given the values in $`S`$. If a slot at $`v`$ belongs to $`S`$, split the test according to this slot and its value, hold it fixed and omit it from the support in the calculation. There are at most $`s`$ such tests contributing for an actual outcome, plus the test without a fixed root.

Only terms with a deleted contact and all slots in $`S`$ retained are needed. Besides the possible fixed root, all supports (including the contact) are contained in one incident block off $`v`$. We use the following bounds.

1. The sum of means of the coefficients, using independent uniform values off the fixed root, is at most $`s^{3r}`$, by (1) of the [step lemma](STEP.md) and the choices of roles. This also holds for the color test.
2. Through any particular slot outside the fixed root the sum of coefficients in **any** realization is at most $`D^{-b/2}`$. For a position test, that slot determines the incident block by linearity. Only polynomially many slot and role choices remain there, and the contact is unspecified, so the last-choice bound applies. For a color test the bound is immediate.

Call these the contact sums. We will bound each by $`s^{-22r}`$ for each of three kinds of deletion.

## 2. A convention for using many small probabilities

Set $`M=\lceil s^{5A}\rceil`$. When we sum products from $`M`$ configurations with disjoint slot supports and specify every value on those supports, we can use (3) of [Primary sampling](PRIMARY.md) if we count only compatible choices with the stated hit-probability condition. Here and below we impose these conditions in the local test. We use supports of at most $`s^2`$ slots per configuration. Thus we may charge the independent uniform mass with factor at most two **per configuration**, by $`(1+s^{-20r})^{s^2}\le2`$. After using this upper bound, sums over disjoint configurations can be enlarged to unrestricted products of their individual masses. When a root is fixed for a position test its value is simply a parameter. We never need the distribution conditional on the draw of the root.

In particular, if all configurations have total independent mean weight $`U`$, their ordered disjoint products have expected sum at most $`(2U)^M`$. If the required lower bound on this sum is $`V^M`$ with $`2U/V\le1/2`$, the probability is at most $`2^{-M}`$. We call this the disjoint product estimate. To get the lower bound it suffices that after any fewer than $`M`$ selections there remains weight at least $`V`$ disjoint from the used slots. We apply the estimate to sums of **all** local witnesses, without requiring that a particular global deletion algorithm select them.

## 3. Certificate weights and the deletion rule

For each [ordinary certificate](LOADS.md) of weight $`w`$, consider each split of its slots into an old part $`U`$ and a free part $`F`$. If its prescriptions hold on $`U`$, form a weighted set on $`U`$ of weight

```math
z=wD^{-|F|}.
```

Give a copy to its test index, and to each slot of $`F`$. Call these recipients indices. For primary capacity certificates use **only** the all-old split and give the copy to its color index. We will require for each index that the weight of sets entirely retained is at most $`s^{-6}`$. Counting splits without requiring that $`F`$ actually becomes free is an upper bound. This condition will imply the corresponding probability sums for the [weighted local lemma](WITNESSES.md), and it precludes $`R_0`$ surviving primary occurrences of one color.

Under independent primary draws, the mean weight through an index, or through a slot of the old part, is at most $`\delta=\exp(-s^{1/4})`$ by [the certificate bounds](LOADS.md). The same bound holds for sets containing specified values on a nonempty collection of at most $`k-1`$ old slots and **at least one other old slot**, when fixing those values. The extra copies cost only a polynomial factor. Empty old parts have deterministic total at most $`\delta`$ at an index.

Perform the following operations on a successful outcome of the probability tests. Each deletion frees the slot.

1. In each round take a maximal disjoint family of realized simultaneous incompatible pairs and delete both slots of each pair.
2. Among realized marks with two or more slots in one round take a maximal disjoint family still present. Delete every slot of each selected mark. Every mark with a unique last draw was already prevented by the update rule. Thus no mark remains entirely old.
3. In the family of nonempty weighted sets above keep only sets whose old slots are all still present. The weighted degree of a slot is the sum on sets containing it, including all index copies. Delete a slot of maximum weighted degree as long as that degree is at least $`h_0=s^{-10A}`$, removing all its incident sets.

At the end the residual nonempty sets have maximum weighted degree less than $`h_0`$. If some index still has total greater than $`s^{-6}`$, greedy disjoint selection there gives ordered products with sum at least $`(s^{-6}/2)^M`$: at most $`Ms^2h_0`$ mass is lost, besides empty sets. The disjoint product estimate with $`U\le\delta`$ precludes this by a local test.

## 4. Contact sums for the three kinds of deletion

In this section omit the fixed root slot, if any, from the support of a contact term. If it is required old it cannot be a deleted contact. All primary support slots used to evaluate the coefficients will be retained, so they are disjoint from the slots of the disjoint deletions in operations 1 and 2.

### Simultaneous pairs

For any specified list of distinct contact slots required to be in disjoint simultaneous pairs, use the following bound. Require that their partners are distinct, outside this list and outside all specified primary support slots. If there are $`l`$ contacts and $`j`$ specified primary draws, the joint probability is at most

```math
(D^{-b/3})^l(2G/D)^j .
```

Indeed expose the rounds chronologically. In a round the declarations from previous rounds made with both hit probabilities at most $`\lambda`$ are fixed. For each possible contact draw, the sum of the probabilities of all incompatible partners at the same position is at most $`2G D^{-b/2}`$ by the degree bound in [Primary sampling](PRIMARY.md). Sum over disjoint partner choices using conditional independence, then over contact draws. The specified primary draws use separate slots. These estimates are uniform in the history.

If the contact sum for operation 1 exceeds $`s^{-22r}`$, first keep at most one endpoint from each selected pair, retaining at least half the sum by taking the larger contribution. Greedy disjoint selection of contact terms now gives a sum of ordered products at least $`(s^{-22r}/4)^M`$ by bound 2 in Section 1. Their expectation, requiring just existence of the indicated disjoint partners, is at most

```math
\big(s^{3r}D^{-b/3}(2G)^r\big)^M
```

by the preceding bound. This suffices by Markov.

### Marks with a tie

In operation 2 the selected marks are disjoint and the chance sum through a given contact is at most $`2k^2s^r/L`$ under independent draws by the [schedule](PRIMARY.md). Pair a contact term with a realized tied mark covering its contact, disjoint from its primary support. Use the union of their slot sets as support and the coefficient of the term as weight. Total independent mean is at most $`s^{3r}2k^2s^r/L`$. For the actually selected marks, the weight through any used slot is at most $`(k+1)D^{-b/2}`$ by disjointness of the marks and bound 2 in Section 1. Hence a sum exceeding $`s^{-22r}`$ gives disjoint products as in Section 2 with $`V=s^{-22r}/2`$. The estimate precludes this.

### Maximum degree deletions

The initial maximum weighted degree is at most $`D^{O_r(s^2)}`$. This follows by listing the certificates through a slot, with at most $`s^2`$ prescribed variables in a bounded-radius neighborhood, and using their displayed weights. Group the degrees at deletion in dyadic intervals $`[h,2h)`$ starting at $`h_0`$. There are at most $`s^{2A}`$ intervals. Suppose one interval contributes at least $`s^{-22r-2A}`$ to a contact sum.

Consider the weighted sets present just before the first deletion in that interval. Their maximum weighted degree is at most $`2h`$, and each contributing contact has degree at least $`h`$ in this family, since degrees can only decrease. Pair each contributing term with every such set containing its contact, weighting by $`gz`$ and using the union of supports. This gives total at least $`h s^{-22r-2A}`$. A slot can block at most

```math
2hD^{-b/2}+2hs^2 D^{-b/2}
```

of this weight. The first part counts intersections with the contact term and the second intersections with the weighted set, summing over its possible contact slots. The latter estimate applies also to the fixed root if it occurs in the weighted set. Exclude that root from the paired witnesses at this negligible cost. Thus greedy selection gives disjoint products with $`V=h s^{-22r-2A}/2`$.

For an upper bound use all possible pairs of this kind. Under independent choices the contact term and the weighted set need **not** be independent. Fix the values in the primary support of the term. The weighted set contains the contact outside this support. Sum over the at most $`2^k`$ possibilities for its overlap with the support. For empty overlap the total conditional mean through the contact is at most $`\delta`$. Otherwise use the conditional certificate estimate of Section 3 for the overlapping slots, with the contact as a further old slot. Hence $`U\le 2^ks^{3r}\delta`$. This suffices even for $`h=h_0`$ and proves the desired estimate.

The three bounds, summed over the at most $`s+1`$ contributing root roles, give the first two requirements of Section 1.

## 5. One free slot in a mark

Fix a slot $`a`$ regarded as free. For each incident block on which it can occur in a mark, sum the probabilities over the choice at $`a`$ for all marks through it, with the other slots primary. Use the actual primary values. Each contribution from a block is at most $`D^{-b/2}`$ by the last-choice estimate. Their sum of independent means is at most $`s^r`$ by (1). For the pair test in Section 1 the block bound is still $`D^{-b/2}`$ and the sum of independent means is at most $`D^{-b/2}`$ as well. To see the latter, condition on one mark and its values including the value at $`a`$. A different slot set in this block has at least one fresh primary variable, so apply the last-choice bound and allow polynomially many choices of the second slot set.

Apply Section 2 to both tests with $`V`$ half the threshold. The supports used in distinct blocks are disjoint since $`a`$ is free. For a block with several possible realizations use the individual tuples or pairs as terms and greedily avoid all previously used blocks, losing at most $`MD^{-b/2}`$. This proves the remaining bounds.

## 6. Simultaneous validity

The local tests above forbid large sums of disjoint products using only the draw and compatibility conditions specified in Section 2, or the simultaneous-pair witnesses in Section 4. They count witnesses without checking the actual choice of maximal families, future deletion order or eventual free status. The certificates in a single set are in one block, a star of blocks, a position, or the neighborhood of a color. The witnesses tested at each fixed root lie within a bounded additional distance of that root beyond the [sampling radius](PRIMARY.md). Even counting all value specifications and all local indices separately, the test count per root is at most $`\exp(s^{2A})`$ since we take a **sum** over the ordered products in one test. The probability bounds are at most $`\exp(-s^{4A})`$. Apply the [local lemma bound](STEP.md) together with the sampling tests. We have proved existence of the required outcome and deletions.
