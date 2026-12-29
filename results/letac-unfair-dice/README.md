# Letac’s dice conjecture with at most two representations per sum

[Green, Problem 28](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.28) · [Issue #1491](https://github.com/1337isnot1337/solved-conjectures/issues/1491) · 12 December 2026

**Theorem.** Let X and Y be independent random variables with finite supports S and T in the integers. Suppose X + Y is uniform on its support and every integer has at most two representations as $`i+j`$ with $`(i,j)\in S\times T`$. Then X and Y are both uniform on their supports. In fact every attainable sum has exactly one representation.

**Scope.** This is a partial result on Letac’s conjecture. The supports may have arbitrary gaps, and the probabilities have no degree or cardinality restrictions. In the unrestricted problem, a counterexample would have to make some sum in at least three ways. The proof uses the exact partner of a single term at a two-term sum.

**Support restrictions.** [Zhiyu Jiang’s 8 December deposit](https://zenodo.org/records/24976083/files/unfair_01_polynomials_paper.pdf#page=1) treats the equivalent polynomial problem. An unfair factorization forces a three-term arithmetic progression in the output support with its smallest exponent removed. This obstruction concerns the positions of possible sums. The two-representation condition here counts how each sum is formed.

**Another sufficient condition.** [Yi Yu, 3 December](https://zenodo.org/records/24767613/files/ext_greensopenproblems_28_green_28_sc_ext2.pdf#page=1) treats at most five atoms of submaximal mass across both variables, as well as a split of one and five. This counts masses below each maximum. Our condition counts representations of each possible sum.

A separate [bound by twinheterodox](https://hexagonmath.org/pdf/2612.00708v1#page=1) says that any counterexample needs at least eight labels, counted across both dice, whose probability is below the maximum on their own die. That count concerns the probabilities on the dice. Our condition counts representations of each sum.

**Three probability values.** [A later paper by twinheterodox, posted 18 December](https://hexagonmath.org/pdf/2612.03877v1#page=1) allows up to four representations of any sum when each die uses at most three distinct positive probabilities. Our two-representation theorem allows arbitrarily many distinct values.

**Verification.** Written proof with self-review and [auxiliary checks](audit.md). No independent review or external refereeing. [Research version](https://github.com/1337isnot1337/solved-conjectures/tree/285dd50f49ebb8b8bc5408d39df762c0f384abae/research/letac-unfair-dice)

**Lean status:** full. The [Lean module](../../lean/Conjectures/LetacUnfairDice.lean) proves the theorem for arbitrary finite integer supports and real probabilities. [Formalization scope](FORMALIZATION.md).

## Written supplement on one lighter label

Suppose exactly one label on one die is less likely than the rest. If the sum is uniform on its support, the most likely labels must form a direct sum of at least two arithmetic progressions. In particular their number must be composite. The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/letac-unfair-dice/translated-supports.md) allows any number of representations per sum. Its [review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/letac-unfair-dice/translated-supports-audit.md) records the external inputs and two independent readings. This supplement has no Lean verification.

The [weight bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/letac-unfair-dice/lighter-weight.md) shows that the lighter label’s probability divided by the maximum is strictly below $`1/\sqrt2`$. A [stronger bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/letac-unfair-dice/first-group.md) puts this ratio below one half when the first progression has at least three terms and the nearer endpoint distance is less than $`(q_2+1)D_2`$, using the length and step of the second progression. This includes every two-progression pattern with at least three terms in the first. The argument also restricts [progressions of sums](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/letac-unfair-dice/progression-runs.md). The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/letac-unfair-dice/lighter-weight-audit.md) covers all three written proofs.

## Proof at a glance

Normalize each die so that its largest weight is one. The first two fractional weights sum to one. Write a and b for the minimum weights. We assume at least one die is unfair and derive contradictions in two cases.

1. [The minima sum to one.](paths.md) At the first fractional label of one die we follow the partners of the labels on the other die. Two paths must meet. Their lengths give a polynomial of small coefficient norm with a small algebraic integer root, which is impossible.
2. [The minima sum to less than one.](count.md) We count missing and repeated images in the partner maps for **all** labels of minimum weight on the first die. Each missing image can be used only once in this count. Equality forces a second weight class. [Repeating the count](second.md) there forces a fractional weight above the maximum.

Both arguments use the following facts. The partner maps and difference triples are from [twinheterodox, §5](https://hexagonmath.org/2612.00755v1). The common maximum and the argument with products of indicator polynomials are from [C. D. Long, §§4–5](https://github.com/octonion/unfair_dice/blob/30e4820264521cabf5d4cfea66468ea2688d92fb/research/arithmetic/coefficient_fields.md). We include proofs.

## Weights and partners

Translate the least labels to zero. Divide each die’s probabilities by its largest probability to obtain weights $`a_i,b_j`$ for $`i\in S,j\in T`$. The sum of the two least labels has just one representation. Its probability is at least the product of the two largest probabilities, since that product contributes to an attainable sum. Hence both least labels have weight one. The same holds for the greatest labels. Thus

```math
\left(\sum_{i\in S}a_i z^i\right)
\left(\sum_{j\in T}b_j z^j\right)
=\sum_{n\in S+T}z^n.
```

Both factors are monic. Each weight is an algebraic integer, being up to sign an elementary symmetric function of roots of the monic polynomial on the right. In particular no product of two weights is $`1/2`$.

A **unit label** has weight one. A **fractional label** has weight strictly between zero and one. Suppose some label is fractional and let d be the first such label on either die. All terms at total d using two positive labels have integral weight. Thus both dice have label d, and

```math
x=a_d,\qquad y=b_d,\qquad x+y=1,\qquad 0\lt x,y\lt1.
```

Every pair whose product of weights is below one has a unique **partner**, the other pair at the same total. Its product is the complement of the first product.

For a fixed fractional label i on the first die, put $`t=a_i`$. For every $`j\in T`$ define $`\phi_i(j)=h`$ by taking $`(p,h)`$ to be the partner of $`(i,j)`$. Then

```math
i+j=p+h,\qquad a_p b_h=1-t b_j,\qquad h\ne j.
```

**Omission.** When $`i=d`$, this map misses $`\max T`$. Indeed, an image $`h=\max T`$ would require $`j\lt h`$, so $`p\lt d`$. Both partner weights would be one. The analogous statement holds with the dice exchanged.

**Difference bound.** At most three pairs can give the same difference $`i-j`$. Indeed, let their weights be $`(s_\ell,t_\ell)`$, one pair for each index $`\ell`$. For distinct indices the two cross terms have the same sum of labels and exhaust it. Thus the matrix with entries

```math
1-s_\ell t_m-s_m t_\ell
```

is diagonal with nonzero diagonal, yet it is a sum of three matrices of rank at most one.

**Collisions.** If distinct j and k have image h with partners $`(p,h),(q,h)`$, then

```math
i-h=p-j=q-k,\qquad a_p b_k+a_q b_j=1.
```

The three pairs in the difference identity exhaust this difference. In particular no image has more than two inputs. Substituting the two partner products gives

```math
b_h=b_j+b_k-2t b_j b_k. \tag{1}
```

We have $`b_j\ne b_k`$ and $`a_p\ne a_q`$. Equality on either side would imply both equalities and make each cross term $`1/2`$.

## Weight classes and their products

Let $`A_s=\{i\in S:a_i=s\}`$ and $`B_s=\{j\in T:b_j=s\}`$. We also use a set of labels for its indicator polynomial, for instance $`A_s(z)=\sum_{i\in A_s}z^i`$. Every product $`A_s B_t`$ has coefficients zero or one. A repeated sum would give two identical products of weights, each $`1/2`$. This also gives uniqueness of differences between the two classes, since a repeated difference gives a repeated sum by crossing.

**Rectangle lemma.** An identity $`D E=U H`$ is impossible when D is a nonempty fractional class of the first die, $`U=A_1`$ and E and H are nonempty classes of the second die. Indeed,

```math
(U E)(D H)=(D E)^2.
```

Remove the lowest powers of z from each of the three products, preserving the identity. The resulting polynomials have constant term one and coefficients zero or one. If their coefficients agree below degree n, the two coefficients on the left at degree n must add to twice the corresponding coefficient of the polynomial being squared. All three must agree. By induction, the normalized products coincide. Comparing the first and third shows that U and D are translates. This is impossible since U contains both endpoints of S and D contains neither.

## The common fractional maximum

Let a and b be the least weights of the two dice. Relabel the dice so $`a\le b`$. Then

```math
a+b\le1,\qquad a\lt1/2,\qquad M=1-ab>3/4.
```

Here $`ab\le1/4`$, with equality impossible by integrality. The smallest product is $`ab`$, so the largest product below one is M by complementation. In particular all fractional weights are at most M. A product M uses a unit label. Put

```math
F=A_a,\quad G=B_b,\quad U=A_1,\quad V=B_1,\quad P=A_M,\quad Q=B_M.
```

Exactly the partners of $`F\times G`$ give the polynomial identity

```math
FG=UQ+PV. \tag{2}
```

The two terms on the right have disjoint supports. Neither is zero by the rectangle lemma, applied in either order. Thus M occurs on **both** dice.

We will use

```math
|F|\ge |U|,\qquad |G|\ge |V|.
```

In fact each $`(p,h)\in U\times Q`$ with partner $`(i,j)\in F\times G`$ gives $`i-h=p-j`$. The pair $`(i,h)`$ determines $`(p,j)`$ by uniqueness of differences between U and G. Thus $`|U||Q|\le |F||Q|`$. Exchanging sides and using $`P\times V`$ gives the other inequality.

The [path argument](paths.md) rules out $`a+b=1`$. The [count](count.md) and [its second application](second.md) rule out $`a+b\lt1`$. Thus no fractional label exists. With all weights one, the polynomial identity in the first section forces unique sums.

[Sources, attribution and checks](audit.md)
