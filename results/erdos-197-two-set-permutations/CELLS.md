# The alternatives at a fixed residue

Use the [limit model](MODEL.md). Fix a generic profinite residue
$`z`$ and suppress it in the notation. For either colour $`C`$ put
$`E_C(x)=\{u:\alpha_C(x,z,u)>0\}`$ and write $`p_C(x)`$ for the
integral of this probability over $`S`$.

Call a colour **eligible** at $`x`$ if $`p_C(x)\ge1/2`$ and the
score on $`E_C(x)`$ is essentially constant. Its label is this score
together with its colour. Call $`x`$ a **wave point** for $`C`$ if
$`p_C(x)\ge1/2`$ and this constancy fails.

Apply the [packing bound](PACKING.md) at fixed $`(x,z)`$. Its
assumptions hold for almost every such pair by Fubini over steps
along one fixed dense flow in the connected group. At any wave
point, up to null sets,

```math
p_C(x)=1/2,\qquad
\alpha_C(x,z,u)=1_{\{\chi(u)-b(x)\bmod 1\,\in(0,1/2)\}}
\tag{1}
```

for some nonzero character $`\chi`$. Indeed the measure of the
possible set is at least the mass, so equality throughout forces
the indicator. The other colour occupies the complementary arc.
At a point with no eligible colour **both** colours are waves.
Use one orientation of each character up to sign. Representations
in (1) are then unique, by the first Fourier coefficient of an arc,
and measurable by countability and that coefficient. By the
[index description](ORDERS.md), for any chosen lift of $`b(x)`$,
the scores on the occupied arc have the form $`f_x(j)`$,
$`j\in\widehat{\mathbb Z}`$, with

```math
f_x(j)\ne f_x(j+1)\quad\text{a.e.},\qquad
\sup_c\Pr_j[f_x(j)=c]\le 1/2 .
\tag{2}
```

All statements in this file are modulo null sets. Only countably many
fixed characters, with one flow chosen per character, are needed.

## 1. Eligible labels and reflection

There are just countably many eligible labels up to a null set of
$`x`$. To see this on a bounded interval, discard the positive-measure
levels of the eligible score function of a colour. For almost every
fixed $`u`$, each remaining level has zero measure of positions, yet
only countably many scores occur on that real line by real atomicity.
Thus the remaining eligible positions with this phase possible
have zero measure. Integrate over $`u`$, using that each eligible
position has phase support of measure at least half.

If $`A`$ is the real set of one eligible label, **all possible**
scores of its colour equal the label score almost everywhere on

```math
D_A=\left\{w>0:\int 1_A(y)1_A(2y-w)\,dy>0\right\}.
\tag{3}
```

Indeed for almost every pair of positions of this label, use independent
phases $`u_1,u_2`$ there as first and middle points. Reflection gives
the third phase $`2u_2-u_1`$. With the first two phases restricted to
their possible sets, the third has density positive almost everywhere
on $`S`$. Doubling is an automorphism and the two sets have measure at
least half. A zero of the convolution can occur only at exact halves
where one translated set is the complement of the other modulo null
sets. A positive measure of such translations would give a subgroup
of periods of positive measure, hence an open subgroup by translation
continuity. Connectedness excludes this, since invariance under all
translations would force constant indicators. The tie rule now gives
(3) by changing real variables. All steps used here lie in the fixed
slice $`\mathbb R\times\{0\}\times S`$.

The sets in (3) are open by bounded truncations, and contain every
density point of $`A`$. In particular on an interval where a colour
is eligible almost everywhere it has a single label. Indeed the
countability just proved gives a positive-measure level, hence a
subinterval of one label. A subinterval $`I`$ of that label propagates
to $`2I-I`$ within the given interval by (3). Here and below this is
the interval of all $`2y-x`$ with $`x,y\in I`$. Iterate.

## 2. Propagation from a pair of waves

Fix the orientation $`\chi`$ and its flow $`\sigma`$ and index map
$`\pi`$ as in [the index description](ORDERS.md). Consider wave
points $`x_1,x_2`$ for $`C`$ with this character, lifted starts
$`b_1,b_2`$ and score functions $`f_1,f_2`$. Suppose both agree with
one function $`f`$ satisfying (2) on a common set $`G`$ of indices
of measure at least $`1-\delta`$, where $`0\le\delta\le1/20`$.
For almost every such pair with $`w=2x_2-x_1>0`$, put
$`b'=2b_2-b_1`$.

Use two phases
$`\sigma(b_i+t_i)+l`$ with the **same** $`l\in\ker\chi`$ and
$`0\lt t_i\lt1/2`$. Their reflection is
$`\sigma(b'+2t_2-t_1)+l`$. The tie rule applies for almost every
$`l,t_1,t_2`$. This follows by integrating over real starts and
steps and independent steps along the fixed flow. In the coordinates
of the first point, Haar is length times Haar on $`\ker\chi`$, and
for fixed positions the flow step parameter is
$`b_2-b_1+t_2-t_1`$. Thus there is no specialization to a null
family of steps in those parameters. This argument holds for
measurable lifts, including integer changes of lift, by a countable
exhaustion.

The variable $`2t_2-t_1`$ has positive density throughout
$`(-1/2,1)`$. Hence the following hold.

* Inside the predicted arc $`b'+(0,1/2)`$, wherever the colour is
  possible, its score equals $`f(j)`$ for indices $`j\in G`$.
* Outside, write the lift as $`b'+t`$ with $`1/2\lt t\lt1`$.
  Present the point also with offset $`t-1`$ and with $`l`$ replaced
  by $`l+\sigma(1)`$. This forces both $`f(j)`$ and $`f(j+1)`$ if
  both indices are good and the colour is possible, contrary to (2).
  Thus outside, even on each typical offset separately, the possible
  fraction of indices and residual phases is at most $`2\delta`$.

The colour cannot be eligible at $`w`$. A constant score permits at
most $`1/2+\delta`$ of the indices inside and $`2\delta`$ outside,
so the total possible mass would be less than half.

If $`w`$ itself is a wave point for $`C`$, its arc is **exactly**
the predicted one. Indeed its indicator differs from the predicted
one in $`L^1`$ by at most $`2\delta`$, since the mass outside is at
most $`\delta`$. The Fourier coefficient at $`\chi`$ of the predicted
indicator has modulus $`1/\pi`$. For an arc from any character other
than $`\pm\chi`$ the modulus is at most $`1/(3\pi)`$, by the Fourier
series of a half-circle. This forces the same oriented character.
Any positive-length protrusion outside the predicted arc would use
all indices there, impossible by the second bullet. With lift $`b'`$,
the new score agrees with $`f`$ on $`G`$ almost everywhere.

## 3. From measurable wave sets to intervals

Near almost every wave point $`x_0`$ of $`C`$ there is an open interval
on which $`C`$ is ineligible almost everywhere. To prove this, split
wave points by character and by short bins for the lifted start,
each of width less than $`1/100`$. In one piece $`W`$, for almost
every index $`j`$ the function $`x\mapsto f_x(j)`$ on $`W`$ has
only countably many values up to null sets. Indeed all the lifted
arcs contain a common open interval. Fix a typical phase there
$`\sigma(s)+l`$ with $`s`$ in this common interval. The index is
$`\pi(l)`$ for every start in the bin. Apply real atomicity at fixed
phase and then Fubini.

For almost every $`x_0\in W`$, the set of $`x\in W`$ satisfying

```math
\Pr_j[f_x(j)=f_{x_0}(j)]> 99/100
\tag{4}
```

has density one at $`x_0`$. Indeed for almost every $`j`$ almost
every point belongs to a level set of density one by the preceding
countability. Apply Fubini and dominated convergence to the local
averages of the mismatch indicator, then Markov's inequality.

Reflect pairs from (4). The common good set has measure at least
$`98/100`$. By Section 2 the output colour $`C`$ is ineligible.
The reflected outputs have positive density of representations
throughout a neighborhood of $`x_0`$, by (3) applied to the set
in (4). This proves the ineligibility assertion, and when an output
is itself a wave it has the same character, its lifted start in
the interval twice the bin minus the bin, and agreement with
$`f_{x_0}`$ on at least $`98/100`$ of indices.

Now suppose $`C`$ is a wave almost everywhere on an open interval.
It has a subinterval $`I`$ where the preceding conclusions apply.
Use lifts in the indicated enlarged bin, of width less than $`3/100`$.
For almost every pair in $`I`$ reflecting back into $`I`$ the common
good set has measure at least $`96/100`$. Section 2 gives

```math
b(2y-x)=2b(y)-b(x).
```

This is exact in the lifts by the width bound. Hence $`b`$ is affine
almost everywhere on $`I`$. For instance average the midpoint identity
with endpoints $`y\pm h`$ over $`h`$ in a small symmetric interval.
This gives a continuous representative on each compact interior
interval. The continuous midpoint identity extends from almost all
pairs to all pairs, giving affinity. The scores $`f_x(j)`$ also agree
almost everywhere with a single $`f(j)`$ on $`I`$. Use an interval of
phases common to the enlarged bin and real constancy at each typical
fixed phase as above.

Thus on $`I`$ we have one character, affine start in a real lift and
a fixed nonconstant index score. Section 2 with $`\delta=0`$ excludes
eligibility on all of $`(2I-I)\cap(0,\infty)`$ and forces the **same
affine description and score** at wave points there. This works also
for starts spanning many turns, by using the affine lift. Iteration
within the original wave interval extends the description to that
interval, and the exclusion of eligibility to its reflected interval.

Finally, if a positive measure of positions have neither colour
eligible, both colours are waves there. Apply the first assertion
of this section simultaneously at a typical such position to obtain
an interval with neither colour eligible. Both waves then extend to
the next reflected interval, since neither can be eligible there.
Iteration gives waves throughout the positive half-line, with affine
starts. Otherwise at almost every position at least one colour is
eligible. This is the desired dichotomy at a fixed residue.
