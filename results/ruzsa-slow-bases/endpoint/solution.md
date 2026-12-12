# Two-sided stability at the rate proposed by Ruzsa

**Theorem.** There is a set $`A\subseteq\{1,2,\ldots\}`$ and there are constants $`0<c<C<\infty`$ such that for **every sufficiently large integer** $n$,

```math
 c\,\frac{\log n}{\log\log n}
 \le \#\{(a,b)\in A^2:a+b=n\}
 \le C\,\frac{\log n}{\log\log n}.
```

This answers the specific example in [Imre Z. Ruzsa, *On a probabilistic method in additive number theory*, Orsay 1989, (2.13) and Problem 2.8, printed pp. 77–78](https://www.imo.universite-paris-saclay.fr/media/filer_public/9e/65/9e659f35-dad7-4d8c-9e10-ab5b06125011/groupe-de-travail-en-theorie-analytique-et-elementaire-des-nombres_1987-1988.pdf#page=76) affirmatively. Pairs are ordered and the diagonal is allowed. The constants can change if pairs are unordered or the diagonal is deleted. No limiting ratio is asserted.

## Proof strategy

We use the project’s [construction for smaller denominator exponents](../README.md) and [finite weight criterion](README.md). In this construction one random choice admits or rejects many integers together. This allows many targets to be checked on the same graph of choices. The danger is that a single pair of choices can supply too many representations of one target. In the low residues, each quadratic group can give two solutions. The product of these twos need not be bounded.

The key change is to color the **normalized** horizontal input in each group. With distinct parabola labels the two roots give two symmetric pairs of different lengths. The [short coloring](coloring.md) separates them. The [prime selection](small-labels.md) makes the labels small enough for the coloring while preserving the counts of sums. Equal labels are sufficiently rare to absorb even the exponential cost of the worst remaining multiplicity.

We detail the changes to the hypotheses and estimates of the criterion. All logarithms in the construction are to base two, except in natural exponentials.

## Choices for the construction

At stage $j$ put $`X=2^j`$ and use

```math
 d=\kappa\log j,\quad z=j/d,\quad
 h=C_h z,\quad B_0=z d^{0.80},\quad
 T=j^\tau,\quad g=A_0 z.
```

Keep [the low powers and their three states](../guards.md), the [quotient corrections](../schedule.md#5-passing-between-moduli), the [endpoint parameter choices](parameters.md) and the [box estimate](boxes.md), with the following modifications. The low modulus and row modulus are $L$ and $R$, and $`H=X/L`$. We write $S$ for the product of the sizes of the parabola label sets over all groups. These parameters vary by stage.

### Odd field degrees

Take the fixed arity bound $`M=2^{65536}+1`$ in place of the former even arity. In particular the full degrees of the guard powers are now of the form $`M^b`$ with $`b\ge0`$, hence odd. Use the same fixed marked suffix rule with $K$ a power of this $M$. In the [digit grouping algorithm](../schedule.md#3-keeping-the-number-of-groups-small), represent a nonzero digit $a$ in base $M$ at level $b$ using a block of size $`aM^b`$ if $a$ is odd. For even $a$ use the two sizes $`(a-1)M^b,M^b`$.

To add one unit of size $`M^b`$ at that level, expose the old digit as individual units and then merge the new list according to this rule, carrying a block of $M$ units when necessary. Reverse to subtract. Treat a separated end block in the same way. To expose one or two specified singleton positions for a matrix change, split their containing blocks down one level at a time. Merge each unused consecutive run of siblings by the same one-or-two-block rule. Undo these changes in reverse order. Every split or merge in this prescription is a single parent versus an odd number at most $M$ of equal children. Use compatible subfield bases as in the [field calculation](../fields.md#2-a-simultaneous-choice-of-scalar-coefficients). A temporary merge uses the actual common child basis and can be undone before changing a child. The fixed bases for the full powers of $M$ are chosen recursively as before. Thus all field degrees are odd, including during changes. No merge crosses a mark boundary.

Here are explicit allowances for the number of groups. Outside an elementary operation there are at most two per level per string. Exposing two paths leaves at most three unused runs per level on those paths, with at most two groups per run, besides the exposed positions. A carry, a borrowing operation or a single split in progress costs $`O_M(1)`$ additional groups and at most a bounded number of extra strings. There are two main powers and at most two guard powers changing length, each with a prefix and a suffix. All other guard powers have one group except during a temporary exposure. Only one operation sequence is needed at once. This gives, very generously,

```math
 r\le 1000\log_M d+O_M(1),\qquad
 2^r\le d^{0.02}
```

eventually, where $r$ counts all groups. The number of operations per update remains polynomial in $d$. None of the update times require even arity. The [constant suffix and rounding argument](parameters.md#1-parameters-and-order-of-choices) applies to this new fixed $M$.

### Denominators and characteristic

For a prime born at epoch size $N$ take

```math
 s_p=\left\lceil 2^{d_N^{1/10}}\right\rceil .
```

Use $`u=1,\ldots,s_p`$ directly as denominators, so the nonlinear term on a group is $`\lambda x^2/u`$. Choose each prime by [the prime-selection lemma](small-labels.md) in its prescribed doubling interval. The interval has lower endpoint $Y$ with $`\log Y\asymp z_N`$, so $`\log s_p=o(\log\log Y)`$. The same estimate applies at the stages using that prime, since epoch ratios and lifetimes are fixed. There are more than enough choices to avoid repetitions. In particular $`\log p\asymp z`$, and uniformly over the active powers $`\log s_p\asymp d^{1/10}`$.

The field proof now gives relative error $`O(s_p^{-1/4})`$ at a nonzero target in each unchanged group. The cumulative error is $o(1)$ since $`r=O(\log d)`$. Nonopposite denominators suffice for the leading-form specialization, and there are still $`j^{O(1)}2^{O(d)}`$ scalar tests per lifetime. Indeed

```math
 \log S=O(d^{1/10}\log d)=o(d).
```

Thus $D$ in [the endpoint estimates](parameters.md) can now be taken of the form $`2^{O(d)}2^{O(d^{1/10}\log d)}`$. This covers all the former costs for labels, periods, carries and field solutions, including their fixed powers. Choose $`C_h`$ as in those estimates, take $`0\lt\tau\lt 10^{-4}`$ sufficiently small for [the box argument](boxes.md) and then $`\kappa>0`$ so small that every required $D$ is eventually at most $`j^{\tau/10}`$. All choices precede that of $`A_0`$.

### Additional data in a key

For every group, on its own field, fix the [coloring](coloring.md) for the prime and the bound $`s_p`$. Append to the [key](../guards.md#2-one-rule-for-all-prime-powers) the color of $`x/u`$, where $x$ is the horizontal input after removing the cyclic shift, if any, and the row translation. There is one fixed color for each such input and label. This refinement uses neither the target nor the other summand.

In each [orbit of the nearby description](../extended.md#2-nearby-graphs-and-their-descriptions), the two translated-back points and the labels are fixed. The colors therefore need be written only once per orbit. There are $`O((1+T)D)`$ orbits for the whole window, counting the gap choices. With $`O(d)`$ prime-field coordinates, their additional cost in bits is

```math
 O\left((1+T)D\,d\,z^{0.997}\right)=o(z).
```

At a transfer an extra plane point is enumerated, rather than included separately in every orbit. Its color is determined by that point and the row and label already available in the enumeration. Thus the description bound $`O(z)`$ is preserved. The count $D$ above enumerates **solutions** before attaching the colors. It need not bound the palette.

No integer or low point has been discarded. Degrees with multiplicity and the old weight bounds for the intermediate graphs cannot increase when the keys are refined, and the distant estimates are on the unsampled points. The [rank and shift estimates](parameters.md#3-intermediate-and-far-comparisons) use the label sizes through the enumeration bounds just checked. The choice of matrix distributions and independence of shifts are unchanged.

## Bounding the exponential moment

Fix any two stages in the nearby window and any target residue in the [finite test](README.md#remaining-finite-test). Let $P$ denote the extra plane modulus, or one when absent. Set $`F=R S_1S_2\sqrt P`$, using the larger row count in a doubling, and let $w$ be the number of low pairs with a given ordered pair of refined keys. The [nearby sum count](../extended.md#1-nearby-sums-after-cyclic-subtraction) gives $`\sum w=O(F)`$.

Call a common group regular if the same quadratic group is used on both sides and it is outside the affected part of a split, merge or single matrix-entry change. With given keys the carry bits are forced by the bins for each prescribed cyclic target. Solve the ordinary powers, then the possibly detached power and then the shared live powers. At each step earlier points determine the shifts needed next. After removing the common linear map on a power, a regular group with distinct labels has at most one solution of the prescribed colors, by [separation of the roots](small-labels.md#separating-the-two-roots). With equal labels it has at most two.

At most one structural change occurs. An affected split or merge of arity $b$ contributes at most $`2^b`$ solutions with fixed labels, and a changed matrix entry involves at most two exposed singleton groups, contributing at most four. These are the [adjacent-change bounds](../fields.md#3-adjacent-changes). The extra plane point, if any, is fixed by its key. Thus for an absolute constant $C_1$,

```math
 w\le C_1\,2^r,\qquad
 w\le C_1\quad\text{if the two labels differ in every regular group},
 \tag{2}
```

taking the larger group count across the two stages, or increasing $`C_1`$ for the bounded change.

It remains to bound the mass of pairs with an equal label in a regular group. Fix such a group at $p$ and require equality of its two labels. At that group, for every prescribed vector target, the upper count becomes at most $`2s_p`$ in place of $`s_p^2+O(s_p^{7/4})`$. This estimate is uniform, including at zero. In the carry calculation the main terms are summed successively in the same order as above. For each fixed earlier solution and hence each next target, the carry fractions sum to one. The group restriction therefore saves a factor $`O(1/s_p)`$ in the upper count. The same-stage lower count used by the criterion has no such restriction and is unchanged up to the new relative error.

For precision, the discrepancy and class rounding error for this restricted sum on the common part is still at most $`O((1+R/T)D)`$, by bounding the errors absolutely over the same lists. This is $`O(R/s_p)`$ since $`R\asymp j`$, $`D\le j^{\tau/10}`$ and $`s_p=j^{o(1)}`$. Reintroducing an extra plane, if present, costs at most its label count times $`\sqrt P`$ as in the unrestricted calculation. A row doubling costs a constant factor. Thus if $`s_{\min}`$ is the least active label count, the total $w$ in exceptional classes is $`O(F r/s_{\min})`$. Equality of labels is decided by the keys.

The classes outside this exception cost $`O(F)`$ for the sum of $`\exp(w)-1`$, by (2). For the others use $`\exp(w)-1\le w\exp(C_1 2^r)`$. Their cost is at most

```math
 O\left(F r\,\exp(C_1 d^{0.02})/s_{\min}\right)=o(F)
```

because $`\log s_{\min}\gg d^{1/10}`$. This proves the required moment bound with $`\theta=1`$.

## Conclusion

Both the moment and the description hypotheses of the [finite criterion](README.md) now hold. Its proof applies with the parameter changes checked above. Taking the fixed multiplier $`A_0`$ large enough, one realization of the choices gives lower counts $`\gg g`$ on $`[4X,8X]`$ from stage $j$ alone and upper counts $`O(g)`$ on $`[X,16X]`$ for pairs whose larger stage is $j$. The first intervals cover a tail and only boundedly many of the second intervals contain any one integer. The union of the stage sets has the stated bounds since $`g\asymp\log n/\log\log n`$ there.

[Sources, audit and tests](review.md) · [Research issue 1533](https://github.com/1337isnot1337/solved-conjectures/issues/1533)
