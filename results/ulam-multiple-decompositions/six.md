# Four systems of six-sets

For four inputs on six positions we prove
```math
 U_4(n,6)\asymp n^{75/19}/(\log n)^{15/19}.
```
This is a **computer-assisted** proof, with a single exact linear arithmetic check. It extends the [two-fewer-input theorem](two.md) to $`q=5`$. The lower examples, the critical parameters and the summation argument there apply as written with $`C=19`$, $`F=25`$, $`k=4`$ and $`r=6`$. The [row and link argument](six-rows.md) gives the critical estimate. We give the sparser range here.

Use [the two-fewer-input sparse estimate](two-sparse.md) with
```math
 \eta=1/62500,\quad Z=25+x,\quad T=5+(1-\eta)x,\quad
 G=1+\eta x,\qquad x_0=5/(3-4\eta),\qquad x_1=501/100.
```
At and above $`x_1`$, $`2Z/3>20=C+1`$ and the sunflower estimate with kernel two suffices. For $`0\le x\le x_1`$ the aim is a common piece of size $`\gg n^{1-T/19}`$. We use exactly the weight normalization, suitability condition (2), embedding and two-input alignment of the sparse estimate. The rates below sum to $`19-T`$. Here $`s=(3+\eta)x`$.

* For $`0\le x\le x_0`$ use the [six-position choices](six-choices.md). The first list works when the largest singleton weight is at most $`19-a`$ and the second works both above this cutoff and at or below s, where $`a=159/40`$. If no common list applies to positive proportions, align two classes of size $`O(n^{1-s/19})`$ as there.
* For $`x_0\le x\le x_1`$, equivalently $`4T\ge Z`$ within this range, use the following ordering lemma.

## Two fixed initial positions

Put $`b=(19-T)/3`$. Every nondecreasing supermodular weight on six positions with empty value zero, total Z and increments at most 19 has a suitable order with rates
```math
 (0,0,b,b,b,0).
```

**Computer-assisted proof.** The [exact check](six_order.py) encodes the negation. It sorts positions by terminal increment, with one real variable for each of the 64 subset weights and one real variable x. As in the [five-position encoding](five-sparse.md) the elementary supermodular inequalities on squares give increasing increments, so imposing the lower bounds on singletons and upper bounds on terminal increments suffices. Both boundaries of the interval in x are included.

For every permutation the negation requires a strict violation of the suitability inequality
```math
 W(y_j\mid S_i)+\sum_{i\lt t\le j} b_t\le19
```
for some $`i\lt j`$. We need only intervals beginning at a positive rate. Removing initial zero rates enlarges the conditioning prefix and preserves the rate sum. Intervals of entirely zero rates are automatic. This also shows that the first pair may be ordered arbitrarily. The last pair may be swapped, since both positions are tested over the same prefixes with identical cumulative rates. Thus the 180 representative permutations in the script suffice. All coefficients are rational and there is no discretization. The [solver receipt](sources.md) records the unsatisfiability checks.
