# A two-colour partition of the positive real line

This is the last, geometric step of the [bounded lag argument](BOUNDED-LAG.md).
All measures on the line are Lebesgue measures. Intervals and partitions
are understood up to null sets.

## Lemma

There is no partition of $`(0,\infty)`$ into countably many measurable
sets of positive measure, called labels, with the following properties.

1. Each label is red or blue. For some fixed $`M>1`$ each label is contained
   in an interval $`[a,Ma]`$ with $`a>0`$ allowed to depend on the label.
2. For each label $`E`$ and each different label $`F`$ of the same colour,
   almost no pair $`x,y\in E`$ has $`2y-x\in F`$.

The second condition uses the **adjacent** terms of a progression.
There is no condition on two equal labels at the endpoints alone.

## Open intervals

For each label let

```math
D_E=\left\{z>0:\int_{\mathbb R}1_E(y)1_E(2y-z)\,dy>0\right\}.
```

This is open by translation continuity, contains every density point of $`E`$,
and by the second hypothesis has null intersection with all other labels of
its colour. For the density point assertion, take $`y`$ near the point $`z`$,
so that a proportion tending to one of these $`y`$ have both $`y,2y-z\in E`$.
In particular, no density point of another label of that colour is in $`D_E`$.

Call an open interval pure if one colour fills it almost everywhere.
Every pure interval is filled by a single label. Indeed choose a density
point of a label $`E`$ of its colour inside it. A neighborhood of that point
in the interval is filled by $`E`$. If $`J=(a,b)`$ is filled by $`E`$, then

```math
(2a-b,2b-a)\cap(0,\infty)\subset D_E .
```

Intersect with the original pure interval and repeat. The successive
expansions exhaust the interval. Thus any pure interval $`(a,b)`$ has
$`0\lt a\lt b\le Ma`$.

There is at least one pure interval. Otherwise both colours have positive
measure in every open interval. Fix a label $`E`$. No other label of its
colour has positive measure in $`D_E`$. On any open interval $`J=(a,b)`$ with
this property, $`E`$ has positive measure in every open subinterval.
Then $`D_E`$ is dense in $`(2a-b,2b-a)\cap(0,\infty)`$. Indeed each open
subinterval there contains $`2y-x`$ for all pairs in some open rectangle
inside $`J^2`$, with a positive measure of pairs from $`E^2`$. Changing
variables gives the density assertion. No other label $`F`$ of the same
colour can have positive measure in this expanded interval, since its
open set $`D_F`$ would then meet $`D_E`$ in a nonempty open interval where
their colour has measure zero. Starting inside $`D_E`$ and iterating now
puts the whole colour in one bounded label, which is impossible.

## Near the supremum

Let $`\lambda`$ be the supremum of $`b/a`$ over pure intervals $`(a,b)`$. Thus
$`1\lt\lambda\le M`$. Work with a sequence of pure intervals with ratios
tending to $`\lambda`$. We may rescale the entire partition separately
for each member of this sequence, since neither hypothesis nor $`\lambda`$
changes. Write $`I=(a,b)`$, suppressing the sequence index, and suppose

```math
a\to x>0,\qquad b\to\lambda x .
```

We can start with $`x=1`$. Denote the label filling $`I`$ by $`E`$.
Call a point foreign if it is a density point of a different label of
the same colour as $`E`$. Let $`t`$ be the supremum of the foreign points
to the left of $`I`$, and $`v`$ their infimum to its right.

These two points exist, and $`t`$ stays bounded away from zero while $`v`$
stays bounded above. For example $`E`$ lies, up to null sets, in
$`[a/M,Mb]`$. The intervals $`(a/(2M^2),a/M)`$ and $`(Mb,2M^2b)`$ must each
meet its colour in positive measure since their ratios exceed $`M`$.
Also $`t\le a`$ and $`v\ge b`$. In $`(t,v)`$ only $`E`$ can occur in its colour.

Neither $`t`$ nor $`v`$ is in the open set $`D_E`$. Consequently each of

```math
(2a-t,2b-t),\qquad (2a-v,2b-v)
\tag{1}
```

is free of $`E`$ up to null sets. This follows directly from the defining
integral using the full interval $`I`$ for the middle term $`y`$. Their
intersections with $`(t,v)`$, if nonempty, are therefore pure in the other
colour.

For all sufficiently late members of the sequence we have

```math
2a\lt t+v\lt 2b .
\tag{2}
```

Indeed if $`t+v\ge2b`$ the first interval of (1) lies in $`(t,v)`$, and its
ratio exceeds $`\lambda`$ for large indices. The inequality is uniform
because $`2b-2\lambda a+(\lambda-1)t`$ is bounded below by a positive
constant. If $`t+v\le2a`$ use the second interval instead, with positive
lower endpoint at least $`t`$ and with $`v`$ in place of $`t`$ in the same
calculation.

It follows that the two intervals

```math
(t,2b-v),\qquad (2a-t,v)
\tag{3}
```

are pure in the other colour. They are on opposite sides of $`I`$, since
neither can overlap it. The ratio bounds give

```math
2b-v\le\lambda t,\qquad v\le\lambda(2a-t).
```

The sum of the two slacks is $`2\lambda a-2b\to0`$. Passing to a subsequence
with $`t\to l`$ gives

```math
0\lt l\le x/\lambda,\qquad
2a-t\to r=2x-l,\qquad v\to\lambda r .
\tag{4}
```

Thus (3) supplies two more sequences of pure intervals, with starting
points tending to $`l,r`$ and ratios again tending to $`\lambda`$. Both
have the opposite colour to the parent. No assumption that the supremum
is attained was used.

## Uniqueness and descent

There is only one possible limiting start in $`(l,r)`$ for a sequence of
pure intervals of the parent's colour with ratios tending to $`\lambda`$,
namely $`x`$. In fact, for a limiting start $`z`$ strictly between $`l`$ and
$`r`$, the whole new interval lies inside $`(t,v)`$ eventually. Its label
has to be $`E`$ and its nearest foreign boundaries must be the same
$`t,v`$. The vanishing slacks for this new sequence give
$`\lambda r=\lambda(2z-l)`$, proving $`z=x`$.

Now apply the construction to the left child in (3), passing to a further
subsequence. Let $`w`$ be the limiting start of its right child. We have
$`w>l`$ and $`w\lt r`$. Indeed $`w=r`$ would make intervals of opposite colours
overlap for large indices. If $`w>r`$, the original right child at $`r`$
would be a second sequence of the left child's colour strictly between its
two child starts, contrary to uniqueness there. By uniqueness for the
original parent, $`w=x`$. Consequently the left child's own left child
starts in the limit at $`2l-x`$.

Repeating to the left subtracts the same positive number $`x-l`$ at each
step. Only finitely many steps are needed to reach a nonpositive start,
whereas (4) always gives a strictly positive one. This proves the lemma.
