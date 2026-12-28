# Four strictly different conclusions of the central sets theorem

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

The central sets theorem gives a way of finding many related sums inside one set. Several versions of the theorem differ in how much freedom we have to change the input sequence from one term to the next. **The four conclusions below are strictly increasing in strength, even on the positive integers.**

Think of the sequences as the columns of an array. Choose successive nonempty finite sets of row indices $`H_1,H_2,\ldots`$ and shifts $`b_1,b_2,\ldots`$. At step $`n`$ use the entries in rows $`H_n`$ of one column $`j_n`$. The target set must contain
```math
 \sum_{n\in I} b_n + P\left(\sum_{n\in I}\sum_{t\in H_n} f_{j_n}(t)\right)
```
for every nonempty finite choice $`I`$ of steps. In the original linear question $`P(X)=X`$. In the polynomial question we must do this for every $`P`$ in a prescribed finite family, with the same shifts and row sets.

1. For any finite list of columns, take the same column at every step. The choices must work for each constant column choice.
2. For any finite list, allow the column to change at every step.
3. For any countable list, allow any of its first $`n`$ columns at step $`n`$.
4. Choose a shift and row set for every nonempty finite set of sequences at once. They must work along every strictly increasing chain of such sets, with a free choice of sequence from each set.

The [first two examples](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/central-sets-strict-hierarchy/PROOF.md) separate 1 from 2 and 2 from 3. They limit arithmetic progressions in different parts of the set. In the [third example](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/central-sets-strict-hierarchy/BRANCHES.md) each countable array has a path through a tree. Every path misses some prescribed differences. A simultaneous choice would force a set realizing all the required differences onto a single path.

Each of the three examples passes the weaker test even for integer inputs and all finite families of integer polynomials vanishing at zero. It fails the next test already for positive inputs and the identity polynomial. Thus the same three sets give all the separations on $`\mathbb Z`$ as well.

This answers [Question 2.9](https://www.impan.pl/shop/publication/transaction/download/product/88518#page=11) and [Question 4.5](https://www.impan.pl/shop/publication/transaction/download/product/88518#page=20) of De, Hindman and Strauss, and [Question 23](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i4p36/pdf#page=12) of Goswami, Luperi Baglini and Patra. The [source comparison and checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/central-sets-strict-hierarchy/AUDIT.md) give the scope, review record and limits of the literature search.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3671) with Claude Opus 5.6.

**Lean status:** full. The implications and all three separations are [proved in Lean](FORMALIZATION.md).
