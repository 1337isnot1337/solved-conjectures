# What is still necessary when the peaks occur

[Statement](README.md) · [Orders](orders.md) · [Checks](audit.md)

Here we allow slowly varying combinations. Work with the **full**
Fourier limit $`K_*`$ from [Section 1](orders.md#1-which-frequencies-are-needed),
calling it $`K`$. We use the rational and root coordinates there.
We make no injectivity assumption on evaluation at the generator.
The marked laws on this full group obey the same triple prohibition,
and [Section 2](orders.md#2-passing-to-slices) still applies.
For score determinism use just the trivial slicing subgroup there.
For countability use real slices as before.

The following observation explains the role of the real support
of a colour. Suppose for almost every $`u`$ the set

```math
A_u=\{x>0:\alpha_C(x,u)>0\}
```

has positive measure in every open interval of the positive line.
Then this colour has a binary order with the
[typical score estimate](orders.md#4-the-group-order).

Indeed, on almost every line the possible positions of this colour
have countably many scores as labels. The adjacent tie rule gives
the [expansion argument](../INTERVAL-DESCENT.md#two-intervals-of-the-opposite-colour)
for this one colour. To recall it, each positive label set $`E`$
has an open set

```math
D_E=\left\{z>0:\int 1_E(y)1_E(2y-z)\,dy>0\right\}
```

containing its density points and excluding all density points of
other labels of this colour. Openness follows by bounded truncation
and translation continuity. Two such open sets for different labels
cannot intersect, since an open intersection would miss the colour
up to null sets. On an interval $`(a,b)`$ inside $`D_E`$ the set
$`E`$ thus has positive measure in every subinterval. Then $`D_E`$
is dense throughout $`(2a-b,2b-a)\cap(0,\infty)`$, since any open
part there receives the reflections of a whole open rectangle of
pairs in the original interval, including positive measure of pairs
in $`E^2`$. No other label can have a density point in the expansion,
since its own open set would meet $`D_E`$. Iterating gives a single
score on the whole colour almost everywhere on this line.

For almost every group progression $`u,v,2v-u`$, there is positive
measure of real progressions in $`A_u,A_v,A_{2v-u}`$. Indeed the
reflected-pair integral using the first two sets is positive on some
open interval in the positive line, by taking two bounded pieces
near the same positive real number. The third set meets this open
interval in positive measure. Consequently the score function of
this colour on the group avoids strict monotone progressions.
The uniformization and arithmetic row argument of
[Section 4](orders.md#4-the-group-order) use only the residue groups
and finite indices of the multiples, so give the asserted binary
order on the full group as well.

It is impossible that **both** colours have this property of their
real supports. Otherwise both binary orders follow, and
[the density argument](density.md) and [balanced case](balanced.md)
give a contradiction. In those arguments $`G`$ may be nontrivial.
In the balanced case the probability one half on the full group
still gives Fourier uniformity, since every red peak was captured.
By countability of rational intervals, some colour must therefore
vanish on a common real interval for a positive measure of group
points, as claimed.

Finally suppose even one colour $`C`$ has positive conditional
probability almost everywhere on the full product. It has the
binary order just proved. We show that the other colour must
then have positive probability almost everywhere too.

If $`C`$ is forced at the second position $`(2x,2u-a\omega)`$
for a fixed anchor $`a`$ of that colour, the anchor comparison
forces $`F_C(2u-a\omega)\le F_C(u)`$ almost everywhere, since the
first colour is possible. Yet almost every group point in the
second position is reached from a lower residue class in this order
using some such anchor. Indeed for any target residue with score
positive, take a finite dyadic class $`s`$ of it strictly above
another class $`r`$ with a gap. Choose an anchor congruent to
$`2r-s`$ modulo twice the modulus for each of the two lifts of
$`s`$, using the lifted value in that expression. On that lift
the inverse image under the anchor map is in $`r`$, by the residue
description of $`2K`$. Each required anchor exists by recurrence,
and its map sends null sets to null sets since it is a scaled
Haar isomorphism onto its parity class, also scaling the real
coordinate by two. Countably many choices suffice. The zero score
is Haar-null, so the forced set must be null.

Thus both colours would be possible almost everywhere, which we
already excluded. Each colour must be absent on a set of positive
product measure. This concludes the second assertion of the
[theorem](README.md).
