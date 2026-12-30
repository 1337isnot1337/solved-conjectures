# When do random monomial algebras have the weak Lefschetz property?

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026

**Answer.** Nagel and Petrović’s [Conjecture 3.9](https://arxiv.org/pdf/2402.17618#page=10) is true. In $`n\ge3`$ variables with $`p=1/D^2`$, random monomial algebras fail the weak Lefschetz property with probability tending to 1. In characteristic zero this happens exactly when $`p\to0`$ and $`pD^n\to\infty`$. Their [Question 5.4(i)](https://arxiv.org/pdf/2402.17618#page=17) on random level algebras has a negative answer for every fixed $`0\lt p\lt1`$.

An algebra has the weak Lefschetz property if some linear form multiplies each graded piece into the next with the largest possible rank. Its Hilbert function, the sequence of dimensions of the pieces, is then unimodal. This means that it never rises after a fall.

## Results

In the first model each non-constant monomial of degree at most $`D`$ becomes a relation with probability $`p`$, and the powers $`x_i^D`$ are added. In the second model the algebra is level. We choose each monomial of degree $`D`$ independently with probability $`p`$ for its socle and condition on choosing at least one monomial. In both models $`0\lt p=p(D)\lt1`$, $`n\ge3`$ is fixed and $`D\to\infty`$.

| Model | Question | Answer |
| --- | --- | --- |
| First | Does the property fail almost surely for $`p=1/D^2`$? (Conjecture 3.9) | **Yes**, and whenever $`p\to0`$ and $`pD^n\to\infty`$ |
| First, $`n=3`$ | Is the Hilbert function [almost surely unimodal](https://arxiv.org/pdf/2402.17618#page=4)? | **No.** It is almost surely not unimodal if $`p\to0`$ and $`pD^3\to\infty`$ |
| Second | Does the property always hold with probability tending to 1? (Question 5.4(i)) | **No** for every fixed $`0\lt p\lt1`$ |
| Second | Does it hold for all $`p`$ far below, or far above, some threshold? (Question 5.4(ii)) | **Below $`D^{-(n-1)}`$ yes** in characteristic zero, and this order is best possible. In positive characteristic there is **no** lower threshold. An upper threshold does **not** exist over any field |

The other negative results also hold over every field. For $`n\ge4`$ and $`p\to0`$ we do not know how often the Hilbert function in the first model is unimodal.

## Idea of the proof

A monomial that is nonzero in the algebra but killed by every variable makes multiplication by a linear form non-injective. Such a monomial already appears in degree about $`p^{-1/n}`$. If we set all variables except $`x_1,x_2`$ to zero, the first relation appears only in degree about $`p^{-1/2}`$. Until then multiplication by a linear form cannot be surjective. For $`n\ge3`$ the first degree is much smaller, so in between the map is neither injective nor surjective.

For three variables, the Hilbert function rises to order $`p^{-2/3}`$ and then falls on average. At every scale between $`p^{-1/3}`$ and $`p^{-1/2}`$ there is a fixed positive chance that it rises for one step. These chances are independent for well separated scales, and the number of scales grows.

For level algebras with constant $`p`$ there are infinitely many $`D`$ such that in some degree the dimension already falls, while all monomials in $`x_1,x_2`$ still survive with probability about $`e^{-n}`$ or more.

The complete argument is in the [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/random-monomial-lefschetz/PROOF.md).

## Verification

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves every numbered statement of the written proof without assumed results. The [audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/random-monomial-lefschetz/AUDIT.md) records the sources, the search for earlier answers and the computer checks on samples.
