# The exact typical order at six

**Theorem.** There is a set $`A\subseteq\mathbb N_0`$ of least order six
with infinitely many elements $`b`$ such that $`A\setminus\{b\}`$ is still
a basis and $`10(A\setminus\{b\})`$ misses infinitely many integers.
Consequently $`S(6)=11`$.

Here $`jA`$ consists of all sums of exactly $`j`$ terms, with repetitions.
Write $`G(A)`$ for the least positive $`j`$ for which $`jA`$ contains all
sufficiently large integers, or infinity if no such $`j`$ exists. The
question of [Grekos, p. 92](https://dml.cz/bitstream/handle/10338.dmlcz/120520/ActaOstrav_06-1998-1_11.pdf#page=7)
and [Plagne, Problem 4](https://gaceta.rsme.es/abrir.php?id=549#page=9)
concerns

```math
S(h)=\max_{G(A)\le h}\ \limsup_{\substack{a\to\infty\\a\in A}}
 G(A\setminus\{a\}).
```

One can allow sets of integers bounded below by translating them. The
[upper bound](https://github.com/1337isnot1337/solved-conjectures/tree/64537da6f4f1775cf15103f796d43510b8627a85/results/grekos-order-growth)
gives $`S(h)\le 2h-1`$ for $`h\ge3`$. This note gives a written proof of
the matching lower bound at six. The general question in
[issue 1620](https://github.com/1337isnot1337/solved-conjectures/issues/1620)
remains separate.

## Strategy and credit

We continue Cinna Davis's
[order-growth construction](https://github.com/1337isnot1337/solved-conjectures/blob/64537da6f4f1775cf15103f796d43510b8627a85/results/grekos-order-growth/blocks.md),
the [finite proposal](https://github.com/1337isnot1337/solved-conjectures/issues/1620#issuecomment-7717163187)
and [implementation notes](https://github.com/1337isnot1337/solved-conjectures/issues/1620#issuecomment-7717186549),
and the [single-mark](finite-extension.md) and
[several-mark](several-marks.md) constructions. The
[order-four proof](order-four.md#strategy-and-credit) also records
the earlier complete-row argument of mk03133-netizen. We use the
[order-five method](order-five.md) of [PR 3059](https://github.com/1337isnot1337/solved-conjectures/pull/3059),
especially its joint recovery of up to four descriptions from the
digits of a putative sum.

A **mark** is a distinguished member of the basis. We want an omission
$`N`$ in ten-term sums avoiding a chosen mark $`b`$. There are three
ways to cover $`y`$ in six terms.

1. A long row supplies six terms. We exclude the danger that $`N-y`$
   is a sum of four avoiding $`b`$.
2. A short row supplies five terms, with $`b`$ added to give $`y`$.
   We exclude representations of $`y-b`$ as a mark plus four terms.
3. Such a representation, if present, supplies a direct solution
   using two marks. These marks may coincide.

A row has one slot for each of its terms. Different choices at the
slots can be mixed. The construction must control **all** the resulting
sums while retaining coverage. In particular, if five short slots
occur in a representation of $`N`$ avoiding $`b`$, we would like to
exhibit a four-term sum for $`N-y`$. The remaining five terms would
then give a sum using $`b`$ and a sum avoiding $`b`$, a contradiction
to the protection defined below.

At order five two complementary triples for $`N-2b`$ force a long
row at a preliminary modulus, leaving only one position uncontrolled.
At six there are two complementary quadruples and a forced row of six.
The two extra positions can fall one on each side. Neither quadruple
need be made up entirely of terms we can specify in advance.

We use three scales.

* At a low modulus $`q`$, record also the intended **intervals** of
  coefficients by which each term can later be increased. Equal
  four-term sums determine the same interval of totals.
* At a multiple $`P`$ of $`q`$, test four-term representations only
  when the recorded intervals permit a collision. One more digit
  rule, using just low labels, forces the five terms opposite a
  complete short row to form another complete row.
* Finally lift representatives $`v`$ to $`v+dP`$. The intervals
  allow coverage by whichever of the three choices is appropriate
  at that height. For the difficult pairs of short rows restrict
  the allowed coefficients inside their intervals. A complete row
  at this last scale now has a genuine complementary quadruple.
  A separate digit rule excludes ten occurrences with no such row.

At every slot affected by the last restriction we retain a
sparse selection that includes both endpoints. Every direct representation that we need
has one slot with an unrestricted interval wide enough to fill the gaps.

## Stages

Use the [order-four invariant](order-four.md#stages-and-the-limit)
with six-term coverage of all nonnegative integers and protection of
every mark $`c`$ in five-term sums. Thus

```math
 c+u_1+\cdots+u_4=w_1+\cdots+w_5
 \quad\Longrightarrow\quad c\in\{w_1,\ldots,w_5\}.
```

Cancellation and padding by unmarked zeros also give uniqueness of
mark multiplicities at lengths up to five. Keep a prefix through a cutoff of at
least one, containing
$`0,1`$ and all marks, with a periodic tail whose allowed residues
contain zero and have full sixfold sum modulo the period. Start with
$`\mathbb N_0`$. Use [the general mark step](order-four.md#adding-a-mark)
at $`h=6`$, with five bands of 24 places and digits
$`28,14,9,7,5`$. Take the new mark as the next cutoff.

Our task is precisely `GrekosExact.GapExtension 6` as defined in
[GrekosExactDefs.lean](GrekosExactDefs.lean). Given any such stage
and any $`b`$ in its finite set of marks $`C`$, preserve the prefix and
the same marks, and realize another stage with a larger cutoff
containing a new omission $`N`$ at order ten on deleting $`b`$.
All marks exceed one. We keep the old cutoff as $`B_0`$.

## Arithmetic and choice of parameters

An upper coefficient $`d`$ lifts a middle representative $`v`$ to
$`v+dP`$. Every slot class will have a nominal closed interval of
integer coefficients in $`[0,L]`$. We also call old singletons
classes. Nonmarks among them have interval $`[0,L]`$ and marks
$`[0,0]`$. A row profile records the ordered list of intervals of
its slots. All profiles will be taken from the following fixed
finite alphabet before numerical parameters are chosen.

Take a radix $`B=1048576`$, an integer $`d_0`$ to be chosen after the
middle construction, and set

```math
 H=B^{d_0+1},\quad G=10^6H,\quad L=100G,\qquad
 \Delta=100\sum_{j=1}^{d_0} B^j,\quad K=5L-55\Delta .
```

Thus $`55\Delta<H/50`$. For a middle target $`0\le N_P<P`$ to be
specified, the gap is $`N=N_P+KP`$. An endpoint is recorded by a triple giving

```math
 jG-\lambda\Delta+e,\qquad
 0\le j\le100,\quad 0\le\lambda\le11,\quad -1\le e\le1 .
```

The endpoint must be in $`[0,L]`$. Admit only nonmark intervals
of width at least $`8G`$, and only lower endpoints below
$`L-G`$. Guarded profiles, used only on certain short rows,
have $`\lambda\le5`$ at every endpoint. Use the canonical triples
$`(0,0,0)`$ and $`(100,0,0)`$ for zero and $`L`$.

An interval sum means the ordinary integer interval from sum of
minima to sum of maxima. Endpoint comparisons, comparisons of sums
of up to ten endpoints with each other or with $`K`$, and all
interval tests below are independent of the final $`d_0`$ once
$`d_0`$ is large. Just compare coefficients of $`G`$, then of
$`\Delta`$ with signs, then constants. For definiteness one can
use $`d_0\ge10`$. In fact $`\Delta>1000`$ then and
$`\Delta/H<100/(B-1)`$, so even $`220\Delta+20<G`$.
We can therefore install these triples as labels
before knowing the size of the high guard.

The following splitting rules will be used. A prescribed total
endpoint $`jG-\lambda\Delta+e`$ is split among the positions by
distributing each of $`j,\lambda,e`$ as evenly as possible among
them, using floor and ceiling. All applications have nonnegative
$`\lambda`$.

* For a long row the nontrivial total endpoint has $`100\le j\le500`$,
  $`\lambda\le55`$ and $`|e|\le5`$. Divide among six. The resulting
  leading coefficients are between 16 and 84, so either a lower
  boundary with upper $`L`$ or an upper boundary with lower zero
  gives allowed widths.
* For an ordinary one-sided short boundary the total has
  $`50\le j\le400`$, $`\lambda\le44`$, $`|e|\le5`$. Divide among
  five, giving leading coefficients between 10 and 80. If the
  total has $`\lambda\le22`$ the five slots are eligible even
  for a guarded row.
* A special anchored short interval will have lower boundary
  $`100\le j\le400`$, $`\lambda\le55`$, $`|e|\le5`$, and upper
  boundary $`K`$. Divide these separately among five. Each upper
  endpoint is $`L-11\Delta`$, so all widths exceed $`8G`$.

The full profile with every interval $`[0,L]`$ belongs to the
alphabet, subject to the row conditions below.

## Low labels

### Two layers at one location

With $`E`$ the current finite prefix, take $`R>12\max E`$,
$`n=2b+R`$ and a prime greater than $`n+12\max E`$. Form $`G_0,G_1`$
by two successive coprime extensions of this prime group. Use
[the incomplete-row device](order-four.md#controlling-incomplete-rows)
at each extension for lengths five and six and signed equations
through ten outputs. Use ten induction steps and primes above 40,
so coefficient differences of size at most 20 remain nonzero.
Include zero and all signed combinations of up to 24 entries of
$`E\cup\{n,R\}`$ among the constants. Thus an equation against a
listed constant forces either one sign to cover every position of
a type, possibly at different inputs, or signed counts to balance
at each type and position.

A type specifies the length, a profile from the finite alphabet above
and a target $`y`$ in the preceding group. Make a separate copy for
every such profile, using all profiles at both layers.
Its preceding coordinates are fixed slot by slot, with sum $`y`$
for a long type and $`y-b`$ for a short one. The new coordinates
from the device provide every lift of the specified sum.
In $`G_0`$ supply both lengths at every prime target, splitting the
preceding sums arbitrarily. In $`G_1`$ give all long types and give
short types exactly when $`n-y\in4D_0`$. Use the previously chosen
outputs of the same length, target on the initial prime and profile
in $`G_0`$ as the preceding coordinates. In detail, a new target
$`(y,z)`$ uses the device input $`z`$ on a long type and $`z-b`$ on a
short one. Select at the preceding layer the slots giving $`y`$ or
$`y-b`$ by this same rule. Here $`A_j`$ consists
of all the outputs at layer $`j`$ and the fixed terms of $`E`$, and
$`D_j=A_j\setminus\{b\}`$. A single output cannot equal a fixed term,
and the difference of two outputs can vanish only for identical
type and position.
Projection carries $`D_1`$ into $`D_0`$.

We record four consequences.

1. Equal four-term sums in $`G_0`$ have the same mark multiplicities.
   If outputs occur, neither sign has five positions. Balance lets us
   cancel the output projections on the initial prime. The remaining
   fixed equality holds over the integers by the prime size. Use
   protection of the prefix and pad with zeros as needed. This property
   passes to $`G_1`$ by projection.
2. A five-term collision at a mark in $`G_1`$ forces the side avoiding
   the mark to be a complete short type. No position of that type is
   on the other side. An all-fixed collision is impossible. Balance
   with outputs would allow cancellation of a common projected slot
   in $`G_0`$, contradicting 1. Only the side avoiding the mark can fit
   a whole type, and any common slot again gives cancellation.
3. A label in $`G_1`$ is **safe** when fixed or belonging to a long type
   of target $`y`$ with $`n-y\notin4D_0`$. Every eight-term sum for
   $`R`$ in $`A_1`$ contains a complete safe long type. Fixed terms
   alone cannot give $`R`$. The positive outputs force a complete type.
   A short type would leave three entries projecting to sum $`e`$,
   so $`n-y=b+e\in4D_0`$ by short eligibility, contradicting 1.
   A long type leaves two entries projecting to sum $`e`$, and
   $`n-y=2b+e\notin4D_0`$ by 1.
4. For $`c\in C`$, an eight-term sum for $`R+b-c`$ likewise contains
   a complete type. The prime size and choice of $`R`$ again rule out
   fixed terms alone. If the complete type is short with target $`y`$,
   its other three terms project to a sum $`e`$ with $`n-y=c+e`$.
   By 1, **every** four-term representation of $`n-y`$ in $`G_0`$
   uses a mark. When $`c=b`$ this contradicts eligibility outright.

### Repetition

Use [the redundant periods](order-four.md#passing-to-redundant-periods)
at 432 locations. At location $`i`$ use the actual prefix through
$`B_{i-1}`$ for $`E_i`$, starting at the given cutoff $`B_0`$.
Use fresh primes coprime to the period so far, choosing $`R_i,n_i`$
at this location. If $`d_i`$ is the product of that period and
$`|G_{i,1}|`$, keep the current set through $`B_i>6(B_{i-1}+d_i)`$
and above $`B_i`$ also require membership in the ordinary long
outputs of $`G_{i,1}`$ using only profiles with every slot $`[0,L]`$.
Call such a profile full. Coverage persists. For a larger target solve
in both periods, lift the six terms into $`(B_{i-1},B_{i-1}+d_i]`$
and add the remaining multiple to one. These representatives already
occur and the increased one satisfies both restrictions. Mark
protection persists by inclusion. These temporary tails need only
full sixfold sums.

Put $`q=\prod_i |G_{i,1}|`$, $`B'=B_{432}`$, $`Z=6(B'+q)`$.
Keep all actual terms through $`Z`$ as old singletons. Write $`n,R`$
for the simultaneous low residues of $`n_i,R_i`$, and choose
$`0\le n_0<q`$ to represent $`n`$. Let

```math
D_*=\{v\bmod q:v_i\in D_{i,1}\text{ except at most once}\}.
```

Old terms except $`b`$ lie in $`D_*`$. Exclude the one possible
location with the old term in $`(B_{i-1},B_i]`$ even if its residue
accidentally passes the test. Elsewhere it is fixed or an ordinary
long output, and only the actual mark can take a marked value.

For $`x\bmod q`$ put $`s=n-x`$ and $`t=x-2b`$, so $`s+t=R`$.
For each profile use a product long row at every $`x`$, selecting
the same profile in all coordinates. When $`s\in4D_*`$, use a
product short row for each profile, of sum $`x-b`$ at all sites where
$`s_i\in4D_{i,1}`$. The short choice exists by projection.
A witness for $`s`$ leaves at most four other sites. At each of
these use four ordinary full-profile long outputs and solve freely in one position,
using different positions at different sites. Hence every slot
belongs to $`D_*`$. Exclude all four possible exceptional locations
of a short row when using its structural labels.

An occurrence now has an old singleton label or a slot of a product
row. This records at least the length, target, profile and slot for
each new term, even when a freely chosen residue happens to coincide
with some other value. At most four locations per occurrence must be excluded to use
its label. At any common remaining location a five-term collision
at a mark has all terms of the side avoiding the mark in short rows,
and no slot on the other side can belong to any of those same
product short rows. This follows from property 2. The same statement
applies with four formal labels summing to $`s`$ on the marked side
of a collision at $`b`$, since only the low coordinates are needed.

### Marked complements

Call a location good for $`s`$ when every representation of $`s_i`$
by four elements of $`A_{i,1}`$ uses only safe labels. Call the
complement $`s`$ marked at a location when its projection to $`G_{i,0}`$
has a four-term representation including a mark. This is a condition
on the residue alone, with no reference to future versions.

If at least ten locations are good for $`s`$, every quadruple
of labelled occurrences avoiding $`b`$ of low
sum $`s`$ uses only old terms or long slots at targets $`x'`$ with
$`n-x'\notin4D_*`$. Indeed at most four of the ten sites are lost
to membership defects, leaving at least six where all four labels
are safe. A short slot is unsafe outside at most four sites.
A long slot with $`n-x'\in4D_*`$ is likewise unsafe outside at
most four, by projecting a witness for its own complement.

If $`s`$ or $`t`$ is marked at a location then that location is good
for at least one of $`s,t`$. Otherwise concatenate two quadruples,
each with an unsafe term. Their sum is $`R_i`$. By property 1 one
of the quadruples also contains a fixed mark. These three distinct
occurrences all lie outside the six positions of the safe long
type forced by property 3, an impossibility.

### Reading coefficient intervals from low data

For actual representatives in the next construction use only
full profiles on auxiliary long rows and on unconditional regular
long rows, the latter being those with $`n-x\notin4D_*`$. These
rows and old singletons are called unversioned. All remaining
rows will have versions verified by tests on their digits.
When checking a labelled occurrence at a common valid site
exclude also the possible four defects of a witness to
$`n-x\in4D_*`$ for a versioned long row of target $`x`$.
The same allowance of four per occurrence suffices, since long
rows have no other structural defects. In formulas involving a
middle target $`X`$, its low target is $`x=X\bmod q`$, and $`N_P`$
will project to $`n`$.

**Uniqueness of endpoints.** At a common valid site, equal
four-term sums have the same multiset of profiles and positions
on the output terms. Indeed, neither side has enough slots for
a complete type, so the signed counts balance. The remaining
fixed terms occur with equal mark multiplicities by the prefix
argument. Every unmarked old term has full interval, whether
fixed at this site or labelled with an ordinary full-profile
long slot. Thus the multiset of intervals is the same, including
the zero intervals of any marks.

Equal five-term sums each with at least one actual mark have the
same mark multiplicities as well. In the absence of a common mark
the low marked-collision rule would force all terms on the other
side to be short. Otherwise cancel a common mark and compare
four-term sums. In particular **all** four-term candidates for
$`X-b-c`$, over *all* marks $`c`$ for which such candidates exist,
have exactly the same aggregate coefficient interval, since the
additional mark contributes zero. All four-term candidates for
$`N_P-X`$ avoiding $`b`$ also have a common interval. These facts
hold before proving any middle protection, since only the low
coordinates are being compared.

**Full positions.** When a forced complete long type occurs in
an eight-term sum for $`R_i`$ or $`R_i+b-c`$, its target $`y`$ in
the preceding layer satisfies $`n_i-y=2b+e`$ or $`b+c+e`$ with
$`e`$ a sum of two terms. Thus $`n_i-y\notin4D_{i,0}`$ by
mark multiplicity. Every actual slot of such a long type must
have full interval at a site chosen outside the at most four
exceptions from a witness to its own long row's eligibility for
a version. A versioned regular long row would have its own
complement projecting into $`4D_{i,0}`$ there. Hence only old
or unconditional full long positions are possible. Additional
exception counts here and below are at most four per occurrence.
A comparison of any two relevant quadruples leaves at least
$`432-32=400`$ sites.

## Short row categories

At low target $`x`$ with $`s=n-x\in4D_*`$ write
$`t=x-2b`$. Call $`x`$ competing when $`t\in4D_*`$.
For a competing target its opposite $`n+2b-x`$ is also competing
and exchanges $`s,t`$.

* Noncompeting rows use unrestricted coefficient
  intervals.
* A competing pair is called marked here when at each of at least
  60 locations at least one of $`s,t`$ is marked. Both sides
  use unrestricted intervals. At a side with at least ten good sites for its own
  $`s`$, require an explicit anchor using
  four unversioned classes as specified below. There is
  at least one such side, since at a marked site at least one of
  $`s,t`$ is good.
* All other competing rows are guarded. Only these require guarded
  endpoint triples and restrictions on their actual coefficient
  sets.

All short rows without an explicit anchor record just four
low labels for $`s`$ and obey the digit restriction (1) below.
Here an unrestricted interval means that every coefficient in it
will actually be available. In particular every unversioned
nonmark and every long slot of full profile has range $`[0,L]`$.
These are the full positions used below.

For competing targets each four-term witness to $`N_P-X`$ avoiding
$`b`$ has at least two full positions, by combining its low
labels with a witness to $`t\in4D_*`$. A candidate for
$`X-b-c`$ has at least two full positions too. Indeed compare
$`c`$ plus this candidate with $`b`$ plus a low witness for
$`t`$. At a common valid site the low collision rule forces a
copy of $`b`$ on the first side, since otherwise that side would
have to consist entirely of short slots despite the mark $`c`$.
If $`c\ne b`$ this copy must be one of the candidate terms.
After removing a copy of $`b`$, the remaining four positions sum to $`t`$. Combine them
with a low witness for $`s`$ to apply the full-position
argument. Marks cannot provide either of those positions. These
uses of low witnesses need their labels only in a common valid
location. They do not require prescribed profile tags on a tuple
outside the actual classes.

## The middle modulus

Take a sufficiently large integer $`u`$ after fixing the low data.
Use

```math
 T=10^{10},\quad U=T/5+100,\quad F=2^{34u},\quad J=2^u,
 \qquad W=qF^J,\quad P=TW,
```

```math
 N_P=(T-1)W+n_0+q\sum_{j\lt J}(F/2)F^j.
```

Thus $`(T-1)W\le N_P<P`$. Represent the middle classes by integers

```math
 z+aW+q\sum_{j\lt J}d_jF^j .
```

Keep the old singletons at their actual values $`z`$ with zero top
$`a`$ and zero digits. We keep occurrences labelled throughout.
The same numerical representative could a priori have several
descriptions. Tests concern the respective occurrences before
taking the union of the prescribed integer lifts. Every admissible
middle representative will have some lift, which can have a
positive lower bound for its coefficient.

The following rules use the [digit format of order five](order-five.md#integer-rows).
Each row records its family, low target, profile and ordered tops, with an
additional tuple as specified below for short rows. At every digit
one slot is free. Its digit is the permitted unrolled slot sum
$`q_j`$ minus the other slots' prescribed nonfree displays. The
permitted sums are independent integer intervals, with a version
pinning some of them to single values. A complete version has one
occurrence at every position of the same row with the same identifier.
It respects the intervals and pins even if its slots come from
different inputs. A class specifies a slot in a row before versions,
or an old singleton. Treat an unversioned row as having a single
implicit version for detecting completion.

**Auxiliary long rows.** At each low target take long slots with
$`z\in(B',B'+q]`$, $`0\le a\le600`$, zero nonfree displays and
$`0\le q_j<F`$. Give these no versions and make the selections
independent of tops. Treat all top choices as a single row for
detecting auxiliary completion.

For both remaining families take $`20\le a\le U`$ at each slot.
Initially take each $`z`$ in $`[0,q)`$ with its specified low label.
Use the representative $`0\le x<q`$ of the low target. Adjust
one $`z`$ by a multiple of $`q`$ to make the sum of the $`z`$'s
equal to $`x`$, including $`b`$ in that sum on a short row.
The adjustment is $`O(q)`$ and may give a signed $`z`$.
Write $`Y`$ for the integer sum of the representatives of
a complete version, again including $`b`$ on a short row.

**Regular long rows.** Take $`0\le q_j<F`$ and require the
sum of tops to be at most $`T+301`$. If $`s\notin4D_*`$ use
the full profile, zero nonfree displays and no versions.
Otherwise use the interval tests below.

**Short rows.** Use them only for $`s\in4D_*`$. Require the
sum of tops to be at most $`T-1`$. All short rows require
versions with interval tests.

At an anchored target include one choice for each quadruple of
unversioned classes avoiding $`b`$ with low sum $`s`$. These classes
are the old singletons and the indicated long slots. Use repetitions
freely, and give no anchored row if no such quadruple exists.
Writing $`z'_i,a'_i,D'_{ij}`$ for the representatives, tops and
digit sets of these four classes, impose

```math
 \sum_k a_k=T-1-\sum_i a'_i,\qquad
 q_j\in F/2-\sum_i D'_{ij}
  +\mathbf 1_{j=0}\frac{n_0-b-\sum_i z'_i-\sum_k z_k}{q}.
```

The set subtraction here means all differences. The correction is
integral. The digits in each chosen class form a product of
intervals independent of all versions. Thus for every complete
anchored version, $`N_P-Y`$ is
literally a sum of four actual terms avoiding $`b`$.

At an unanchored target include a choice for every ordered quadruple
of **low labels** avoiding $`b`$ of sum $`s`$. The entries are old
singletons or positions of product rows, forgetting tops, versions
and all choices of tuples. Regular and auxiliary long positions can
be distinguished. Hence the list is fixed in advance, even for
labels belonging to other unanchored rows. The usual range is
$`0\le q_j<F`$. Set

```math
 D=\lfloor F/6000\rfloor,\qquad B_m=1000.
```

At a guard digit above position zero a nonfree short slot displays
$`D`$ and all other nonfree slots display zero. Call the guard
**fixed for the tuple** when its free-slot table avoids the four
specified labels for every row and identifier matching each label.
A singleton always counts as avoided. At every such guard impose
the smaller interval

```math
 F/2-4D-B_m\le q_j\le F/2+B_m. \tag{1}
```

This rule depends only on the table and finite row data. It asks for
no information about which identifiers will be admitted.

**Size checks.** All nonfree displays are nonnegative and below
$`F/600`$. All low corrections at digit zero have size below $`F/100`$
for large $`u`$. The four anchor digit sets are in $`[0,F-1]`$, so
$`|q_j|<4F`$ and $`|d_j|<5F`$. The digital part has magnitude below
$`10W`$. Each new term exceeds $`B'`$. Every representative is below
$`(U+11)W`$, with auxiliary entries below $`602W`$ and old terms
below $`W`$. In particular

```math
 4(U+11)+1\lt T,\qquad 6\cdot602+4(U+11)\lt T-1 .
```

A sum of four representatives with two marks is below $`P`$.
Six auxiliary entries with any four representatives sum to less than
$`N_P`$, even allowing mixed tops. In any equality of the indicated
lengths the signed carry after the low correction has absolute value
at most $`B_m`$. This follows by induction using at most ten digits of
magnitude below $`5F`$, a possible target digit $`F/2`$, and division
by $`F`$. The same bound works when one row's digits are replaced by
their unrolled sums.

### The interval tests

Offer all choices of the finite data subject to these rules.
For a row let $`I`$ be the sum of its slot intervals.
The mark $`b`$ on a short row contributes zero. For a quadruple
of classes, with repetitions allowed, let $`I'`$ be the sum
of their intervals. A candidate sum takes one representative
in each of the four classes, independently choosing any versions
required there. Require the following absences **modulo**
$`P`$ for every complete version, testing only the listed classes.

1. At a regular long row with a version, certify
   $`N_P-Y`$ absent from candidates avoiding $`b`$ for which
   $`K\in I+I'`$.
2. At every short row, for each $`c\in C`$, certify $`Y-b-c`$
   absent from candidates for which $`I\cap I'\ne\varnothing`$.

At an explicitly anchored short row also impose
$`I\subseteq[K-(4-r)L,K]`$ where $`r`$ is the number of marks
among its four anchor terms. Every nonmark of this tuple is
unversioned, hence will have the whole interval $`[0,L]`$.
This additional condition concerns just the finite headers.

The tests will use the following size consequences. On an
unanchored short version the normalization, top bound and
$`0\le q_j<F`$ give $`0\le Y<P`$ exactly. On an anchored short
version this follows from the equality for $`N_P-Y`$ and the
individual size bounds. In the short tests modular equality is
therefore integer equality, since four representatives plus two
marks also give a value below $`P`$. On a regular long version
$`0\le Y<(T+303)W`$, and

```math
 (T+303+4(U+11))W\lt N_P+P .
```

Thus $`Y`$ plus a quadruple congruent in total to $`N_P`$ must
equal $`N_P`$.

The lists of classes in these tests depend only on the finite
data already specified. The comparison of symbolic endpoints
uses no final high digits. In particular the negative tests do
not inspect any acceptance set or any actual upper coefficients.

## Middle guards and certificates

We give the changes to [the certificate construction at order five](order-five.md#schedules-and-tests).
All candidate tests here have arity four. There are no tests on incomplete
five-tuples. In particular the number of candidate class quadruples in any row
is fixed before $`u`$.

### Schedules

An identifier specifies a partial assignment of unrolled digit sums
and one refutation per candidate. A candidate is an ordered quadruple
of classes, with repetitions, omitting $`b`$ in the long-row tests.
Use the interval filters above. Include each mark's test separately
on short rows. An accepted identifier gives one version, pinning
its assigned digits. The slots
of a version have a common word differing only in a class header
containing the slot number. The word has symbols in $`[0,2^u)`$,
including the individual identifier bits at known positions. Use one
common padded word length and one fixed position for the class
header, which is a single symbol for large $`u`$.

Use blocks of 31 digits starting at zero. In the first 30 positions
of each block cycle the free position by row length and set all
nonfree displays to zero. These are resets. Every candidate has
a simultaneous nonfree reset in each complete block. For each length
there is a position not requested in any of the at most four
occurrences of that length. Apply the Chinese remainder theorem to
the two cycles of lengths five and six. Thus any interval between
successive simultaneous resets, including the initial and terminal
intervals, has fewer than 62 internal digits.

Use the last positions of blocks for the following guards and
readings, with unused positions filled by an arbitrary fixed guard.
Truncate the schedule at $`J`$.

* For each sample of at most 45 identifier bits use every table
  choosing a free position by row and sampled value. Unversioned
  rows have constant selections within a table, ignoring the bits,
  with auxiliary tops grouped. At these guards use the displays
  $`D`$ and zero prescribed above. A list of at most ten occurrences
  has at most 45 pairs, so one distinguishing bit per distinct pair
  of identifiers of a common row suffices. In the absence of a
  complete version choose a missing position for each sampled value
  in each row. The same tables permit the simultaneous constant
  selections on disjoint product rows used for (1).
* For each candidate choose a selection making all four occurrences
  nonfree independently of identifiers. Use the least missing position
  per row, grouping auxiliary tops. If $`k`$ occurrences are versioned,
  reserve one reading for every monomial of degree 1 through $`k`$
  in the symbols of the word, including repeated indices. Each
  nonfree versioned slot displays 10000 times this monomial in its
  own word, and unversioned nonfree slots display zero. These displays
  are below $`F/600`$. When $`k=0`$ no readings are needed.

All choices here use finite row information or the indicated few
bits. In particular the test whether a table is fixed for a tuple
in (1) considers all sampled values, without any acceptance test.

### Modular carries

For one candidate let $`z,a`$ be the total low representatives and
tops of the row slots, and $`z',a'`$ the corresponding totals of
the candidate. For the long test put

```math
 a_*=T-1-a-a',\qquad
 e_j=F/2-q_j+\mathbf1_{j=0}(n_0-z-z')/q .
```

For the short test at $`c`$ put

```math
 a_*=a-a',\qquad e_j=q_j+\mathbf1_{j=0}(z-c-z')/q .
```

A nonintegral low correction immediately refutes the candidate.
Otherwise the candidate gives the required equality modulo $`P`$
exactly when its digits admit carries

```math
 c_0=0,\qquad c_j+\sum_i d_{ij}-e_j=F c_{j+1},
 \qquad c_J\equiv a_*\pmod T .
```

This follows by dividing by $`q`$ and working modulo $`TF^J`$.
All carries have magnitude at most $`B_m`$ by the earlier bound.
Use all terminal values in this range satisfying the congruence.

Split only at the candidate's simultaneous nonfree resets. The
candidate digits there are zero, so $`c_j\equiv e_j\pmod F`$ gives
at most one bounded incoming carry. It fixes the outgoing carry too.
A failure of the congruence or bounds gives a local refutation.
On an interval propagate the possible carries between the prescribed
ends using the actual digit sets. At an empty interval require the
two endpoint conditions simultaneously. Include both outer boundary
intervals. Given the words, every digit set is an integer interval,
possibly a singleton. At free slots use the unrolled interval minus
all the other displays, imposing pins when supplied. This includes
the anchored sum of four independent negative intervals with a
translation and the restriction (1). Thus local paths concatenate
to a global path with genuine allowed digits, since each slot's
digits can be chosen independently.

### Bounded witnesses

We use the [joint recovery and pivot argument](order-five.md#joint-recovery-of-the-words)
with $`k\le4`$. For clarity the reading of a monomial with required
sum $`S`$ of its values imposes

```math
 |10000 S-e_j-Fc_{j+1}|\le B_m,\qquad 0\le10000 S\lt F/10 .
```

Hence there is at most one reading. For any small set of $`p`$
symbol positions, recover the multiset of the restricted words.
Encode each restriction in base $`2^u`$. The monomial readings
give the first $`k`$ power sums by expansion, then the monic
polynomial by Newton's identities. Recover and verify its integer
roots with multiplicity by the binary search in the cited proof,
in time polynomial in $`p,u`$. Check every reading on the subset,
all symbol ranges and the joint multiset of class headers.
When $`k=0`$ use the known classes directly.

A refutation may exhibit a failure of a reading, decoding, the
headers, a local condition of one word or an interval carry test.
Use one joint set of positions for all symbols required by the check.
Try all at most 24 assignments of words compatible with the headers.
In an interval allow supplied pin indices for each assignment, using
only verified active pins at the indicated digit and otherwise
enlarging the digit set to the whole unpinned interval. Require failure
for every compatible assignment. For other displays in the same
row use the word with its class header changed to the corresponding
slot. Use the actual selections also at internal resets, guards and
readings. This is sound for every genuine tuple and every completion
of the queried target digits.

For completeness suppose no local refutation exists. Overlapping
decodings agree as multisets on the intersection by uniqueness.
Start with the header and adjoin a pivot position whenever it
increases the number of distinct restrictions. At most three
additions are needed. Every individual symbol is then determined
on each pivot class, including repeated words. Adjoining any one
check's positions to the pivots gives exactly the restrictions of
these whole words, since each additional symbol is forced separately.
Doing this for each reading and local word check shows that the
words are genuine. For an interval include all applicable pin
indices and fields for every possible matching. Permuting words
of equal headers leaves the sum of the digit sets unchanged, so
an impossible interval would fail for every matching. Hence all
intervals are feasible for the same whole words. Concatenation
gives an actual tuple. This proves existence of a bounded failure
whenever the candidate is absent.

### Order of choices

Fix the low data and rows first, and let $`M_0`$ bound the number of
candidates per row. A joint query can use $`10^6`$ positions. At
each of fewer than 62 internal digits, each of four occurrences
uses at most 45 selector bits, five other displays of degree at
most four, and at most 24 pin fields of 40 symbols each. A field
contains the flag, address, sign and enough base-$`2^u`$ limbs
for a value of magnitude below $`4F`$. Headers, pivots and local
word checks fit as well. Each query uses fewer than $`10^{26}`$
target digits, by the bound $`(10^6+4)^4`$ on monomials together
with the interval and boundary digits. Allow $`10^{26}(M_0+1)`$
pins and pad each identifier to $`10^{32}(M_0+1)u`$ bits. Each
pin uses less than $`100u`$ bits, and a refutation needs fewer
than $`10^{10}`$ fields of $`u`$ bits for query positions, check
and interval indices, orderings and pin indices. The reading
addresses are calculated from these data. All indices fit for
large $`u`$.

Use the [local verification of order five](order-five.md#local-verification).
A deterministic universal machine running a fixed validation
program checks the identifier format, distinct
addresses, permitted values of every pin, zero padding and one valid
refutation per candidate. Every queried digit sum must be among the
pins. A word carries the class header, identifier bits, directly
indexed limbs and an accepting computation history of this validator
padded to a common time bound $`\tau`$. Check initial tape and
header agreement, bit and limb consistency, nearby transition cells,
boundaries, acceptance and padding by separate bounded tests. In
checking a decoded word only common program data, finite lists and
sizes are compared to the checking machine's own data. The decoded
row and identifier must agree with that word's own fields.
Require zero in every unused word field, checked one cell at a
time. Checking one transition never runs the decoded computation.

The verifier runs in time polynomial in $`u,\log\tau`$. It uses
direct indexing into words of size polynomial in $`u,\tau`$ and
arithmetic on indices, without scanning a history. Samples, tables
and monomial addresses are directly indexable. For weakly
increasing zero-based indices $`i_0,\ldots,i_{d-1}`$ of a
monomial, rank the strictly increasing indices $`i_j+j`$ by
$`\sum_j\binom{i_j+j}{j+1}`$. Rank samples by their already
strictly increasing indices. Inverting the ranks needs only
successive binary searches, since the sizes are at most 45.
Table sizes for 45 sampled bits and the fixed rows are independent of $`u`$.
The exponent in the time bound is independent of the eventual
polynomial chosen for $`\tau`$. Choose $`\tau=u^a`$ for sufficiently
large fixed $`a`$, then $`u`$ sufficiently large. The guard and
reading counts, including the reset spacing, are polynomial in
$`u`$ and fit in $`J=2^u`$.

Take all accepted identifiers and their actual words. For an allowed
vector satisfying the absences against this set choose one failed
test per candidate and pin the union of the queried digits to the
vector's values. The bounds give an accepted identifier. Conversely,
within every complete version the pins force the same refutations.
This proves soundness for every mixing of a version and existence
of a version for each eligible vector. Keep all the resulting
representatives. We call them nominal representatives to distinguish
them from the final integers obtained by lifting.

## Coverage and choice of boundary profiles

Work with the fixed set of admitted nominal occurrences. For
$`X\in[0,P)`$ let $`\mathcal S`$ denote the set of actual four-term
representations of $`N_P-X`$ by nominal representatives avoiding
$`b`$, and let $`\mathcal D`$ denote the set of actual four-term
representations of $`X-b-c`$ for any $`c\in C`$. These are
integer equalities. By uniqueness of endpoints their respective
common intervals, when the sets are nonempty, can be written
$`[a_s,b_s]`$ and $`[a_t,b_t]`$.

For an integer $`X+kP`$ with $`0\le k\le5L`$ we describe
how to select a profile and a version. At every occurrence
outside a guarded short row use **all** coefficients in its
interval. For a guarded short slot the next section gives the actual coefficient set, retaining at
least its endpoints. The full nominal interval of totals may
overestimate what is available, but it always contains the actual
sum. The intervals we use for coverage will be realized as proved
below. Take $`x=X\bmod q`$ and use its associated $`s,t`$.
When $`\mathcal S`$ is nonempty, $`s\in4D_*`$ and
$`X\ge N_P-4(U+11)W>300W`$.

### Producing the middle representatives

The old singletons at coefficient zero cover all targets through
$`Z`$ by the temporary coverage and nonnegativity. Auxiliary
long rows cover every integer from $`Z`$ to $`300W`$. The six
low representatives sum to at most $`Z`$. Subtract their sum
and divide by $`q`$, take the first $`J`$ ordinary base-$`F`$
digits as the $`q_j`$, then distribute the remaining quotient,
between zero and 300, among the tops.

For a regular long row use $`Y=X`$ if $`X\ge300W`$, otherwise
$`Y=X+P`$ when $`k>0`$. After subtracting the normalized $`x`$,
divide as before. The quotient for the tops is between 299 and
$`T+300`$, attainable by six allowed tops. On a versioned row,
any interval choice satisfying the required absence for this
$`Y`$ admits a version. When $`Y=X+P`$ the coefficient needed
is $`k-1`$ and there is no possible opposing quadruple, since
$`Y>N_P`$.

For a short row we will have $`\mathcal S`$ nonempty and want $`Y=X`$.

* At an anchored row use the four actual terms of one witness in $`\mathcal S`$.
  The good-location argument makes their classes unversioned. Their
  tops total at most $`4U`$, so the required five tops total between
  $`T-1-4U`$ and $`T-1`$, within $`[100,5U]`$. The actual digits
  give the required unrolled sums.
* Otherwise use the four low labels of a witness in $`\mathcal S`$ and subtract
  $`x-b`$ from $`X-b`$. Divide by $`q`$ and use ordinary base-$`F`$
  division as above. The quotient, between 299 and $`T-1`$, is
  attainable by five tops, since $`5U=T+500`$. At any guard fixed
  for these labels, their four digits total between zero and $`4D`$.
  Adding the witness to $`X`$ gives $`N_P`$, so the ordinary digit
  $`q_j\in[0,F)`$ satisfies (1) by the carry bound. Indeed the
  interval in (1) lies strictly inside $`[0,F)`$, so reduction
  modulo $`F`$ creates no other possibility.

Both constructions again give a version whenever the interval
conditions and the corresponding absences hold.

### Selecting the profile

**Long rows.** If $`\mathcal S`$ is empty take a full regular long row.
As before use $`X+P`$ when $`X<300W`$ and $`k>0`$, lowering the
coefficient by one. Old and auxiliary coverage supplies the
small $`k=0`$ case. If $`\mathcal S`$ is nonempty and the target is
noncompeting, it suffices to use a low long row whenever
$`k<K-4L`$, of total interval $`[0,K-4L-1]`$. This is disjoint
from every possible opposite height. For a competing target use
low and high long rows respectively when

```math
 k\lt K-b_s,\qquad k>K-a_s,
```

with intervals $`[0,K-b_s-1]`$ and $`[K-a_s+1,6L]`$.
Here $`a_s,b_s`$ each have at most two contributions from
nonfull positions, so their $`\lambda`$ totals are at most 22.
The new endpoints have $`\lambda`$ between 33 and 55. Their
other fields satisfy the long splitting rule. In every case
the required absence follows from the chosen interval and
the common range of all candidates for the same residue.

**Direct target.** In all remaining cases $`\mathcal S`$ is nonempty.
When $`\mathcal D`$ is nonempty and $`k\in[a_t,b_t]`$, we can use one of
its tuples and add $`b,c`$. We justify actual availability of
every such coefficient below.

**Short rows without an explicit anchor.** If $`\mathcal D`$ is empty
choose the full profile. When $`k<a_t`$ choose
$`[0,a_t-1]`$. When $`k>b_t`$ choose
$`[\max(b_t+1,50G),5L]`$. In both cases the new endpoint has
leading coefficient at least 50, since $`k\ge K-4L>99G`$.
All upper or lower sums use at most four slots with
$`\lambda\le11`$ and errors of size at most one. On competing
targets at most two of those slots are nonfull. Hence the
ordinary splitting rule gives eligible profiles, including the
guarded bound. Thus the chosen interval misses the common interval of all direct
candidates when any exist, and the necessary short version is present.

**Short rows with an explicit anchor.** Every witness for
$`\mathcal S`$ is unversioned, with $`r\le2`$ fixed marks. Thus
$`[a_s,b_s]=[0,(4-r)L]`$.
If $`\mathcal D`$ is nonempty we claim $`k\ge a_t`$. In fact
$`k\ge K-(4-r)L`$. For $`r\ge1`$ this is at least
$`2L-55\Delta`$, and at most two nonfull positions of a direct
candidate have total lower bound at most $`2(L-G)`$.
For $`r=0`$ there is a common valid location at which
$`t`$ is marked. Indeed the pair is marked at 60 or more locations.
Even excluding four sites per occurrence of the anchor and direct
quadruple, and four for a low witness for $`t`$, at least one
of these remains. The actual anchor has no marks there, so
property 1 rules out a marked representation of $`s`$. After
removing the copy of $`b`$ from the direct side,
the remaining four-term sum has a fixed mark and at least two
full positions. Hence at most one positive minimum is possible,
and $`a_t\le L-G<K-4L`$. This proves the claim. Consequently,
when $`\mathcal D`$ is nonempty we are in the case $`k>b_t`$. Use

```math
 I=[\max(K-(4-r)L,b_t+1),K],
```

dropping the $`b_t+1`$ term if $`\mathcal D`$ is empty. The special
anchored splitting rule applies. All absences hold and the row
has the required coefficient range above its actual anchor.

## Actual coefficient sets and the upper guard

For each nominal occurrence at a guarded short slot $`i`$ with
interval $`[l_i,u_i]`$ first give it all coefficients $`l_i+jH`$
and $`u_i-jH`$ inside that interval for $`j\ge0`$. Their successive gaps are at most $`H`$.
Additional coefficients from the next construction may only
shrink these gaps. This applies even if the occurrence is never
used in a high row. Every other slot has its whole interval.

**Why a direct tuple is available.** Combine the low labels of
one actual witness in $`\mathcal S`$ and any fixed direct tuple at $`c`$.
At each common valid site their sum is $`R_i+b-c`$. If a full
long type occurs, at least two of its six positions are among
the four direct slots and these have actual range $`[0,L]`$.
Otherwise a full short type occurs, using at least one direct
slot. The three leftover slots, together with $`c`$, represent
its complement in layer zero by property 4. If no site gave a
full long type, assign each of at least 400 common valid sites to
one of the four direct slots of this kind at that site. Some
direct slot therefore has its row complement marked at least 100
times. This row cannot be guarded. Its interval has width
at least $`8G`$. In all cases one slot has an actual interval of
width at least $`H`$. All other slots have both endpoints and gaps
between successive available values at most $`H`$. Adding these
sets to the first interval gives every integer between the
aggregate endpoints, since translates by consecutive values
overlap or are adjacent.

**High rows.** Consider the uses of guarded short rows above.
For an admitted version choose its five numerical representatives
giving $`X-b`$ and one actual witnessing quadruple for $`N_P-X`$
with nominal interval $`[a_s,b_s]`$. This whole interval is
attainable since two positions have full range $`[0,L]`$ and
the other two have both endpoints in that range. High rows for
these fixed data must cover

```math
 [v_-,v_+]\cap[K-b_s,K-a_s],\qquad
 v_-=\sum_i l_i,\qquad v_+=\sum_i u_i .
```

Use all eligible choices of the finite numerical data, including
middle versions and witnesses, fixed before $`d_0`$. This is
exactly the intersection needed for a guarded short row. The
selected coefficient lies in its profile interval, and the long
choices have already covered everything outside
$`[K-b_s,K-a_s]`$. Every complete selection within one high
row must keep its sum in the intersection.

For $`k`$ in the intersection with $`k\le(v_-+v_+)/2`$ write
$`k-v_-=tH+r`$ where $`0\le r<H`$. Choose nonnegative integer
tops $`t_i`$ summing to $`t`$ with

```math
 l_i+t_iH+H-1\le u_i .
```

This is possible since reserving $`H-1`$ and rounding down
costs less than $`2H`$ per slot and
$`(v_+-v_-)/2\ge20G`$. In detail, the nonnegative capacities
$`\lfloor (u_i-l_i-H+1)/H\rfloor`$ sum to more than
$`(v_+-v_-)/H-10\ge t`$. Choose deterministically for each $`t`$,
independently of $`r`$. For larger $`k`$ use
$`v_+-k=tH+r`$ and subtract displacements from the $`u_i`$.
In either case $`t\le5L/H`$ is bounded independently of $`d_0`$.

For each sign and $`t`$, the permitted $`r`$ form an integer
interval in $`[0,H)`$. Split it into $`O(\log H)`$ binary
prefix boxes, each prescribing some initial bits from the most
significant end and leaving the rest free. Take the maximal
dyadic subintervals, at most two at each length. Each box is a
product of sets of radix-$`B`$ digits since $`B`$ is a power
of two. A single high row fixes the finite numerical data,
sign, $`t`$ and box. Give the entire digit $`r_j`$ at each
position to one selected slot and give zero to the other four.
The slot coefficients are then

```math
 l_i+t_iH+\sum_{j:\ i\text{ selected}}r_j B^j
 \quad\text{or}\quad
 u_i-t_iH-\sum_{j:\ i\text{ selected}}r_j B^j .
```

Use all permitted choices of the digits. Add these choices to the
corresponding occurrences of the fixed middle representatives.
They remain within the nominal bounds. Mixing one coefficient from
each position of the same high row gives a permitted $`r`$
and hence a sum in the required intersection.

There are $`O(d_0+1)`$ high rows with a constant depending on
the completed middle model. Index them by distinct binary
identifiers of common length $`O(1+\log d_0)`$. At positions
$`1,\ldots,d_0`$ use every sample of at most 45 identifier bits
and every table selecting a position in $`\{1,\ldots,5\}`$ by
sampled value. This takes $`O((1+\log d_0)^{45})`$ positions,
since the table size is bounded independently of $`d_0`$.
Choose $`d_0`$ large enough, and fill unused positions and digit
zero by an arbitrary selection. Among any at most ten occurrences
from these high rows, if none of the high rows is complete, some
digit above zero makes all nonselected. Indeed distinguish every
pair of different identifiers with one sampled bit, then choose
a missing position for each resulting class. Coefficients from
the initial grid are always treated as nonselected.

## Mark protection and omission for the finite lifts

At this point take the union of all the prescribed lifts $`v+dP`$.
Each marked value is still only its own singleton by the low
labels. Each lift retains the low residue of its occurrence.
If a value admits multiple descriptions use any one in the
following arguments.

Suppose a five-term equality has a mark $`c`$ on one side with
no $`c`$ on the other. At a common valid location property 2
forces all five terms avoiding $`c`$ to be short. No occurrence
on the marked side belongs to a product row used on the other.
If the five do not make one complete version, no version is
complete even across both sides. Use a simultaneous nonfree
middle guard. The five short displays oppose at most four.
The discrepancy lies between $`D`$ and $`5D`$, which the
incoming carry cannot cancel modulo $`F`$.

A complete short version instead gives $`Y-b-c`$ by the four
opposing representatives modulo $`P`$. This is an integer equality
by the size check, so the two sides have the same coefficient
sum. Their nominal intervals intersect, contradicting the short
version's test. This proves protection.

Now suppose ten terms avoiding $`b`$ sum to $`N=N_P+KP`$.
If no middle version is complete, a simultaneous nonfree guard
gives at most $`10D`$ against $`F/2`$, impossible. Auxiliary
completion fails by size, since even the ten middle
representatives sum to less than $`N_P`$ in that case. A
complete regular long version has an opposing quadruple, giving
equality of middle sums without wrap. Its low complement
rules out an unconditional row. On a versioned row $`K`$
belongs to the sum of the two intervals, so the test excludes
the quadruple.

We have a complete short version. An explicitly anchored version
is impossible. Its four actual anchor terms give $`N_P-Y`$, and
its five coefficients have sum $`k\in[K-(4-r)L,K]`$, so
$`K-k`$ can be supplied by the four anchor slots. This gives
an actual integer equality between $`b`$ plus four terms and
the five other terms avoiding $`b`$, contrary to protection.

Take a complete unanchored short version of low target $`x`$.
The other five slots represent $`b+s`$ modulo $`q`$. Put them
against $`b`$ and the version's four low labels of sum $`s`$.
At a common valid site the five slots are short and none of their
product short rows is used by the four labels. If the five slots
do not form a complete version, choose a guard fixed for the four
labels and simultaneously nonfree for all five slots. Such a table
exists. On the product rows used by those four labels choose a slot
missing from their at most four positions, independently of every
other row parameter and identifier. On the disjoint rows of the five
slots distinguish different identifiers by samples as in the guard
construction above and choose missing slots there. Both prescriptions
apply at a single guard. The digit sum of the ten terms is now
$`q_j+5D`$. By (1) it lies in

```math
 [F/2+D-B_m,\ F/2+5D+B_m],
```

which cannot give $`F/2`$ modulo $`F`$ with the bounded incoming
carry. This proves that both short versions must be complete.
Their low targets add to $`n+2b`$. Thus the two low
complements are exchanged by $`s,t`$ and the pair competes. A
marked pair would have an explicitly anchored side, already
impossible. All ten occurrences must therefore be guarded.

If a high row is complete, let $`k`$ be its sum of upper
coefficients. Its fixed middle quadruple of sum $`N_P-X`$
can supply $`K-k`$, by the high intersection condition and the
two full positions. This again contradicts protection at $`b`$.

Otherwise take the high guard with all positions nonselected.
Each of the ten signed digits there is $`-100\lambda`$ with
$`0\le\lambda\le5`$, including all grid and endpoint choices.
The required digit of $`K`$ is $`-5500`$. For the carry check,
the initial value is $`(\sum v_i-N_P)/P`$, of magnitude below
ten for the middle representatives $`v_i`$. A digit of a lifted
coefficient below $`H`$ in the given signed expansion has
magnitude at most $`B+501`$, including the unit error at zero.
All leading terms in $`G`$ or $`H`$ vanish modulo $`H`$.
Since $`12+10(B+501)+5500<12B`$, division by $`B`$ keeps the
carry bounded by 12 in every position below $`H`$. At the selected
guard the discrepancy is between 500 and 5500, impossible modulo $`B`$.
This proves the omission.

## Restoring the tail

The finite lifts cover every $`X+kP`$ with $`0\le X<P`$ and
$`0\le k\le5L`$. They also cover $`k=5L+1`$ for
$`0\le X\le P/15`$. Indeed $`N_P-X>4(U+11)W`$ in that case,
so $`\mathcal S`$ is empty. Use the full regular long row with
coefficient $`k`$ or $`k-1`$, both within $`[0,6L]`$.

Put $`T_0=(5L+1)P+1200W`$. All finite lifts and $`N`$ lie
below $`T_0`$. Starting at $`T_0`$ add every integer having
residue modulo $`q`$ either zero or any of the six slots of
a full-profile product long row. These residues contain zero
and have full sixfold sum. The omission is unchanged. In a
five-term collision at any mark the new terms are structurally
long outputs or fixed zeros at every location. The low argument
still forces all five terms avoiding the mark to be short. But
these five together are strictly less than

```math
 5LP+5(U+11)W=(5L+1)P+555W\lt T_0 .
```

Thus neither side could use a new term. Protection persists.

For $`y\ge T_0+Z`$ take the six auxiliary low representatives
for $`y\bmod q`$ in $`(B',B'+q]`$. These values are available
with zero tops, digits and coefficients. They sum to at most
$`Z`$. Increase one by the difference between $`y`$ and that
sum. This difference is a multiple of $`q`$ at least $`T_0`$, so the
increased term is in the new tail. Since
$`1200W+Z<P/15`$ for large $`u`$, these targets overlap
the range already covered.

Every old term through $`B_0`$ has been kept, and no new term
is that small. Take the next cutoff to be $`T_0`$. It exceeds
$`N>B_0`$, and the tail above it has exactly the prescribed
residues. This completes the gap step.

## Limit and scope

After adding mark number $`j\ge1`$, make a gap at mark number
$`1+\nu_2(j)`$, where $`\nu_2`$ is the exponent of two. This
index is at most $`j`$ and takes each positive value infinitely
often. Take the union of the fixed prefixes. Nonnegativity
makes coverage and omissions permanent once the target is
below a cutoff. Every finite equality appears in some prefix,
so protection persists in the union.

Each marked deletion is still a basis. Replace every occurrence
of the removed mark $`b`$ by $`b`$ copies of one and pad by
zeros to obtain order at most $`6b`$. Infinitely many omissions
at order ten exclude all orders below eleven by the same
padding. The established upper bound gives order eleven at
all but finitely many of the marks, proving $`S(6)=11`$.

If five terms sufficed for all large integers, fix one mark
$`b`$ and six other distinct marks. Choose a gap $`N`$ at
$`b`$ large enough that $`N-c\in5A`$ for all six other marks
$`c`$. Each representation must use $`b`$, since otherwise
appending $`c`$ and four zeros contradicts the gap. Thus
$`N-b`$ has a five-term representation using each of the six
marks in turn. Protection would force one representation
to contain all six, which is impossible. Zero padding excludes
smaller orders too. This proves least order six.

The existing Lean files give the [mark extension](GrekosExactMark.lean),
the [limit implication](GrekosExactLimit.lean) and the conditional
theorem [`GrekosExact.order_of_gap_extension`](GrekosExactOrder.lean).
The [least-order argument](GrekosExactLeast.lean) proves that the
protected limit has least order $`h`$ and that deleting a mark
$`b`$ leaves full sums of length $`hb`$. These conclusions hold for
all $`h\ge3`$ assuming `GrekosExact.GapExtension h`. At six the
extension remains a written proof. The low and middle layers, the
complete-row analysis and the periodic tail are outside the formal
verification.

The [interval proof](GrekosSixLift.lean) shows that one sufficiently
wide full slot fills the gaps between available coefficients in the
other slots. The [selector proof](GrekosSixSample.lean) constructs a
schedule distinguishing at most ten identifiers by 45 sampled bits
and proves there is room for it when the number of rows grows at
most linearly. The [upper guard proof](GrekosSixGuard.lean) then
rules out the gap for at most ten guarded occurrences with no complete
row. It takes the middle representatives, endpoint bounds and the rule
for distributing the digits as inputs.

From the repository root, with the pinned Lean dependencies built, run

```sh
(cd lean && lake env bash ../research/grekos-exact-order/verify_orders.sh)
```

The [order-six verifier](https://github.com/1337isnot1337/solved-conjectures/blob/e5ea2b64b351aed47c678ef3456cb6ea2419730c/research/grekos-exact-order/verify_orders.sh)
rebuilt nine existing modules and fourteen research modules, checked
57 theorem signatures and thirteen additional statements, audited the
57 theorems for standard axioms and ran `leanchecker`. The [current
script](verify_orders.sh) retains the checks of the ten-term omission
hypothesis and least order at six and adds the [general checks](general-order.md#lean-verification-and-finite-checks).

From this directory run `python3 -I -B check_six.py` for the
[finite arithmetic checks](check_six.py). They cover middle digit
margins and 1,365 reset patterns, 606,177 endpoint splits evaluated
at $`d_0=10`$, all 1,275 upper guard digit and carry cases, and
mixing in 19,011 dyadic boxes at small radices. The checks do
not instantiate the cyclic groups, the validator or the basis.

Clear1nsight used OpenAI Codex for the construction, the arithmetic
checks and separate reviews of the proof.
