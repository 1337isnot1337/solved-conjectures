# The exact typical order at five

**Theorem.** There is a basis $`A\subseteq\mathbb N_0`$ of least order five
with infinitely many elements $`b`$ such that $`A\setminus\{b\}`$ remains a
basis and $`8(A\setminus\{b\})`$ misses infinitely many integers. Consequently
$`S(5)=9`$.

We use the [definition of typical order](order-four.md) and the established
[upper bound](https://github.com/1337isnot1337/solved-conjectures/tree/64537da6f4f1775cf15103f796d43510b8627a85/results/grekos-order-growth).
It gives $`S(h)\le2h-1`$ for $`h\ge3`$. All sums are of exactly the indicated
length, with repetitions.

## What changes from order four

The [order-four proof](order-four.md) arranges an omission $`N`$ on
deleting a chosen mark $`b`$. A target $`y`$ has a long row of four ordinary
slots, a short row with one additional copy of $`b`$, or a direct
representation including two marks. The key step at order four is that
two complementary pairs for $`N-2b`$ must together use a complete long
row in an earlier group.

At order five a long row has five slots and a short row has four.
Two complementary triples for $`N-2b`$ have six terms. A complete long
row controls five of them, leaving one unrestricted. This leads to an
asymmetry. At each location **at least one of the two triple sums**
can use only the safe labels defined below. Repeating the
groups forces two kinds of short rows.

* An anchored row uses a specific triple of unconditional classes to
  supply a representation of $`N-y`$ throughout the row.
* For the other rows, a potential complementary four-term sum would
  have to consist entirely of anchored slots. We certify the absence
  of such sums unless they form one complete anchored row, which is
  already excluded by uniqueness.

This second test uses longer certificates. Only the unanchored rows
need them, and the test concerns only the shorter descriptions of
anchored rows. This separation is what makes the size estimates work.

The argument builds on Cinna Davis's
[order-growth construction](https://github.com/1337isnot1337/solved-conjectures/blob/64537da6f4f1775cf15103f796d43510b8627a85/results/grekos-order-growth/blocks.md),
the [single-mark](finite-extension.md) and [several-mark](several-marks.md)
finite extensions, and the
[all-orders finite proposal in issue 1620](https://github.com/1337isnot1337/solved-conjectures/issues/1620#issuecomment-7717163187).
In particular that proposal uses the complete special row in a
representation of $`N-2b`$. See also the
[order-four attribution](order-four.md#strategy-and-credit) for the
earlier complete-row method.

## Stages and marks

Use the [stage invariant](order-four.md#stages-and-the-limit) with
the following parameters. Retain a prefix through a cutoff $`T`$,
containing $`0,1`$ and all marks. Above $`T`$ take all terms with residues
in $`P`$ modulo $`d`$, where $`0\in P`$ and $`5P`$ is full. Require five-term
coverage of all nonnegative integers and uniqueness at each mark $`c`$
in four-term sums. This means

```math
c+u+v+w=w_1+w_2+w_3+w_4\quad\Longrightarrow\quad
 c\in\{w_1,w_2,w_3,w_4\}.
```

Cancellation and padding with zeros give uniqueness of multiplicities
also at shorter lengths. Start with $`\mathbb N_0`$, cutoff at least one,
and no marks.

At each stage use the [mark operation](order-four.md#adding-a-mark)
at $`h=5`$. It uses the cyclic lemma at parameter six, so $`M>48`$,
$`0\in B`$, $`5B`$ is full modulo $`M`$ and $`4B-4B`$ avoids $`[12,36]`$.
The four bands of twenty places each have digits $`24,12,8,6`$.
For any of the four possible nonzero multiplicities, the total in
its band is 24 before carrying. At most fourteen places are spoiled
by the other summands and the signed carry has absolute value at most
four. The new mark is the new cutoff.

We next make a gap at any chosen mark $`b`$ in the present mark set $`C`$,
keeping the prefix through this new cutoff.

## Low residues

### Three layers

Use the [incomplete-row device](order-four.md#controlling-incomplete-rows)
through length eight for types with four or five slots. The proof there
applies unchanged with eight induction steps. A signed pattern has at
most eight supported inputs, and primes greater than 20 still keep
nonconstant coefficient vectors nonconstant. In particular an equation
against a listed constant forces either a full type of one sign, possibly
at different inputs, or balance at each type and position.

We give the [three-layer construction](order-four.md#three-low-layers)
with its new tests. For a finite prefix $`E`$ with the protected marks
take $`R>6\max E`$, put $`n=2b+R`$, and start on a prime greater than
$`n+8\max E`$. Add successive coprime factors from the device to form
$`G_0,G_1,G_2`$, writing $`A_k`$ for the available elements in $`G_k`$ and
$`D_k=A_k\setminus\{b\}`$. Keep every member of $`E`$ fixed at its actual
residues. In the device include zero and all signed combinations of at
most ten elements of $`E\cup\{n,R\}`$ as constants.

At each step a type records a target $`y`$ in the preceding group and a
length. A long type uses five slots summing to $`y`$, a short type four
slots summing to $`y-b`$. At layer 0 use both types for every target
on the initial prime, splitting the two sums arbitrarily there. In
layers $`k=1,2`$ use long types everywhere and short types when
$`n-y\in3D_{k-1}`$. Use the preceding layer's chosen outputs, position
by position. Each new factor provides every lift of the required sum
by the device. Include all these outputs in $`A_k`$ along with $`E`$.
The single-output test separates every output from $`E`$. The test on
a difference of two outputs forces identical type and position if
they coincide. Projection between layers carries $`D_k`$ into $`D_{k-1}`$
and only a mark itself projects to that mark. This makes the short
choice available at each step, including in $`G_2`$ for any $`x`$ with
$`n-x\in3D_2`$. Retain labels on occurrences even when numerical values
are repeated.

Three properties follow.

1. In layer 0 a triple containing a mark cannot equal a triple avoiding
   it. If outputs occur, balance is necessary since neither side has four
   positions. After projection to the initial prime cancel the balanced
   outputs. This leaves a forbidden equality of fixed sums of length
   at most three. With no outputs the fixed condition applies directly.
   The assertion passes to layers 1 and 2 by projection.
2. In layer 2 a four-term collision at a mark forces a complete short
   type on the side avoiding the mark, with no slot of that type on the
   other side. Indeed the all-fixed case is excluded. Balance would
   allow cancellation of a common slot on projection to layer 1,
   contradicting property 1. Only a short type fits, and any slot of it
   on the other side would again give a cancellation.
3. In layer 1 call a label **safe** if fixed in $`E`$ or belonging to a
   long type whose target $`y`$ in layer 0 satisfies $`n-y\notin3D_0`$.
   Every six-term representation of $`R`$ in $`A_1`$ has at least five safe
   occurrences. Six fixed terms cannot suffice by the choice of $`R`$
   and the initial prime. The device forces a full type by positivity.
   A short type would leave two terms projecting to $`e,f`$, which gives
   $`y-b+e+f=R`$, hence $`n-y=b+e+f\in3D_0`$ by short-type eligibility.
   This contradicts property 1. A long type leaves one term projecting
   to $`e`$, and $`n-y=2b+e\notin3D_0`$ by the same property. Thus the
   entire long type is safe.

### Old terms and defects

Use [redundant periods](order-four.md#passing-to-redundant-periods)
at 32 locations. Write $`B_0`$ for the cutoff after adding the mark.
At step $`i`$ use the actual prefix through $`B_{i-1}`$ as $`E_i`$ and build
the three layers with all primes coprime to the current period. The
integers $`R_i,n_i`$ are chosen separately at each location. Write $`d_i`$
for the product of the current period and the new order of $`G_2`$.
Keep the current set through $`B_i>5(B_{i-1}+d_i)`$, and beyond it
also require membership in the union of the new long outputs.
Coverage persists. For targets above $`B_i`$, solve independently in
the two periods, lift into $`(B_{i-1},B_{i-1}+d_i]`$ and add the
remaining multiple to one term. The terms of this interval satisfying
both restrictions already occur. Below the cutoff the former
representations persist. Uniqueness holds by inclusion.

Let $`m`$ be the product of the 32 new group orders, $`R'=B_{32}`$ and
$`Z=5(R'+m)`$. Retain all present terms through $`Z`$ as old terms. Future
additions will be above $`R'`$. Discard the temporary restrictions, retaining
the data of the groups. Use $`A_{i,k},D_{i,k}`$ at location $`i`$ and a bar
for projection from layer 2 to layer 1. Write $`R,n`$ for the simultaneous
residues modulo $`m`$. Set

```math
D_*=\{v\bmod m:v_i\in D_{i,2}\text{ except at most once}\}.
```

Each old term other than $`b`$ belongs to $`D_*`$ modulo $`m`$. Exclude its
one possible location with value in $`(B_{i-1},B_i]`$ even if the
residue happens to pass the test there. At every other location it
is fixed in $`E_i`$ or has an ordinary long label. Only a mark itself
can then have that mark's low value.

For $`x`$ modulo $`m`$ put $`s=n-x`$ and $`t=x-2b`$, so $`s+t=R`$.
Use the product of the long choices at every $`x`$. When $`s\in3D_*`$,
also use the product of the short choices for $`x-b`$ at all locations
with $`s_i\in3D_{i,2}`$. A witnessing triple leaves at most three locations
without this guarantee. At each of those choose three ordinary entries
and solve for the fourth freely, assigning the possible defects at these
locations to different positions. Thus each new term belongs to $`D_*`$
modulo $`m`$. Exclude all of a short row's at most three arbitrary locations
when using the slot labels of that row. All marks are avoided at the
remaining locations.

### Which side is anchored

Say that location $`i`$ is good for a sum $`s`$ when **every** representation
of $`\bar s_i`$ by three members of $`A_{i,1}`$ uses only safe labels. This
depends only on the layer 1 projection. Each location is good for at least
one of $`s,t`$. Otherwise concatenate two witnesses, each with an unsafe
label. Their six-term sum $`R_i`$ in layer 1 contradicts property 3.

Call a short row at $`x`$ **anchored** if at least eight locations are good
for $`s`$. Call a class **unconditional** if it uses no version. These are fixed
terms and the indicated ordinary slots below. Any long row requiring
an absence test has $`s\in3D_*`$. The following observations distinguish
the two cases.

* For an anchored row, every actual triple avoiding $`b`$ representing $`s`$
  modulo $`m`$ uses only fixed or unconditional labels. Of the eight
  locations at most three are lost to membership defects of the triple.
  On the remaining at least five, all three projected labels are safe.
  A short slot is unsafe except at up to three locations. A long slot
  subject to an absence test is also unsafe except at up to three, since
  its own row's complement belongs to $`3D_*`$ and hence projects into
  $`3D_{i,0}`$ at all but three locations. Neither kind can occur in
  the triple.
* For an unanchored short row, suppose four actual terms avoiding $`b`$
  represent $`b+s`$ modulo $`m`$. Look outside at most $`3+4\cdot3=15`$
  locations, accounting for a witnessing triple for $`s`$ and the four
  terms' label restrictions. At each remaining location, property 2
  forces all four terms to come from short rows, with common layer 1
  target $`2b+\bar s_i`$. The projected complement of **each** of those
  rows therefore equals $`\bar t_i`$. At least $`32-7=25`$ locations
  are good for $`t`$, of which at least ten remain. Consequently each of
  the four summands comes from an anchored short row.

## Integer rows

Use the [integer class format](order-four.md#integer-classes-and-their-ranges).
After the low groups and the old prefix have been fixed choose a sufficiently
large integer $`u`$ and put

```math
L=2^u,\qquad Q=2^{12u},\qquad H=mQ^L,\qquad
 N=n_0+100000H+m\sum_{j\lt L}(Q/2)Q^j,
```

where $`0\le n_0<m`$ represents $`n`$. In particular
$`100000H\le N<100002H`$.

An individual term has the form

```math
z+aH+m\sum_{j\lt L}d_jQ^j.
```

Here $`z`$ is its chosen low representative and $`a`$ is its top. Keep
old terms as singletons with $`a=0`$ and zero digits. Choose a labelled
expansion per occurrence. A row includes a low target, ordered slot
labels and all the tops, and an anchor when required. Its slot classes
are specified before any versions. Each bounded choice of top gives a
separate class. At every digit one slot of the row is free. The others
have prescribed displays. Allow a specified interval of sums $`q_j`$
of the slot digits before carrying. The free digit takes $`q_j`$ minus
the other displays. A version may pin $`q_j`$ at some positions to one
allowed value. Individual slot sets for a fixed version are products of
independent digit sets. Thus even a sum mixing all positions from
different inputs of the same version respects the allowed intervals
and every pin.

Write $`A`$ for the full set of old terms and all slots included below.
We will give a finite rule defining versions whose tests certify the
stated absences in $`A`$. All ranges of tops below allow every integer
choice satisfying the stated sum conditions.

**Small and very large terms.** At every low target take the long slots
with representatives in $`(R',R'+m]`$, tops in $`[0,4200]`$ or at least
110000, nonfree digits zero and free digits in $`[0,Q-1]`$. The free slot
in this family is independent of the tops. To list a bounded slot, one
may set the other tops to zero, even when the slot was used alongside
a very large term. Include also $`aH`$ for every
$`a\ge110000`$ with all digits zero and the fixed low label $`0\in E_i`$
at every location. These multiples satisfy all low conditions on unmarked
fixed labels. The eventual tail has period $`H`$, contains residue zero
and has full fivefold sum modulo $`H`$.

Indeed for $`y\in[Z,20000H]`$ or $`y\ge120000H`$ subtract the sum of
the five representatives in the row for $`y`$ and divide by $`m`$. This
is nonnegative. Assign its digits below $`Q^L`$ to the free positions.
In the first interval the remaining quotient is between zero and 20000
and can be distributed among five tops up to 4200. In the second interval
it is at least 119999 and can be given to one slot, leaving the others
with top zero. The same digit assignment on the very large lifts gives
all residues as five-term sums modulo $`H`$.

**Other long rows.** Take $`z\in[0,m)`$, tops in $`[1000,25000]`$
and $`0\le q_j<Q`$. For $`s\notin3D_*`$ use unconditional rows with
zero nonfree digits. For $`s\in3D_*`$ require a version certifying,
for the resulting integer $`y`$ of residue $`x`$,

```math
N-y\notin3(A\setminus\{b\}).
```

**Short rows.** For $`s\in3D_*`$ take the four slots of low sum $`x-b`$,
with $`z\in[0,m)`$ and tops in $`[1000,26000]`$. Let $`y`$ be $`b`$ plus
their integer sum. Every version must certify

```math
y-b-c\notin3A\qquad(c\in C).
```

At an anchored target use all triples of bounded unconditional classes
avoiding $`b`$ with combined residue $`s`$. Allow old singletons and repeated
classes. Include no short row at this target if there is no eligible
triple. For a particular anchor let $`z_i',a_i',D'_{ij}`$ be the three
representatives, tops and digit sets. Choose tops for the four slots
adding to $`100000-\sum_i a_i'`$ and impose

```math
q_j\in Q/2-D'_{1j}-D'_{2j}-D'_{3j}
      +\mathbf 1_{j=0}\frac{n_0-b-\sum_i z'_i-\sum_k z_k}{m}.
```

The correction at zero is integral. The three anchor digit sets are
determined independently of all versions. By their product structure
every complete version gives $`N-y`$ as an actual triple avoiding $`b`$.

At an unanchored target use $`0\le q_j<Q`$. Add a test that $`N-(y-b)`$
is absent from all sums of four anchored short slots **unless the four
slots form one complete version**. This concerns labelled occurrences.
For a complete version there must be one of each position of the same
row with the very same identifier.

All prescribed nonfree displays will be between zero and $`Q/100`$.
The low correction is smaller in absolute value than $`Q/100`$ for large
$`u`$. Anchor digits are between zero and $`Q-1`$, so the anchored $`q_j`$
lie between $`-2.51Q`$ and $`0.51Q`$. All slot digits have absolute value
below $`4Q`$, and the whole digit contribution has absolute value below
$`8H`$. Every new term exceeds $`R'`$. A small term is at most $`4202H`$.
Every bounded term is below $`26010H`$. Terms at least $`110000H`$ cannot
enter the gap or any of the tests, since $`4\cdot26010=104040<110000`$
and $`N<100002H`$.

## Consequences of the digit rules

We prove below that a row requiring tests has a version for each allowed
vector of digit sums satisfying all its absences. Conversely the tests
hold for every complete sum from any one admitted version. Moreover, if
at most eight slot occurrences do not include all positions of a single
row and version, some guard digit above position zero has every occurrence
nonfree. At this digit short slots display $`\lfloor Q/1000\rfloor`$,
long slots and fixed terms zero. Group the small and very large rows
independently of tops in this assertion.

**Uniqueness comes first.** Suppose a four-term sum with a mark $`c`$
equals one avoiding $`c`$. Choose a low location suitable for every label,
excluding at most $`7\cdot3`$ places for the other seven terms. By low
property 2 the right side consists of short slots and the left terms
use none of those same rows. Thus no very large term occurs on either
side. A complete right version violates its test at $`c`$. Otherwise
there is no complete row even across both signs, so the guard digit
has four short displays against at most three. This is impossible.
The signed carry has absolute value at most 100. Indeed after dividing
by $`m`$, put the fixed low correction into digit zero. It has size less
than $`Q/100`$ for large $`u`$, and each step adds at most eight digits
of absolute value below $`4Q`$ and divides by $`Q`$. The guard discrepancy
lies strictly between 100 and $`Q-100`$.

**Coverage.** Old terms cover through $`Z`$, and the first family handles
the small and very large ranges. For $`20000H\le y\le120000H`$ take
$`x=y\bmod m`$. Subtract the five low representatives in the other long
row for $`x`$ and divide by $`m`$. The low $`L`$ digits give allowed $`q_j`$.
The remaining quotient is between 19999 and 120000, so five tops suffice.
This works unconditionally when $`s\notin3D_*`$. Otherwise it works by
the version test if $`N-y`$ has no triple avoiding $`b`$.

Now suppose $`N-y`$ has such a triple. Then $`y\le N`$. If $`y-b-c\in3A`$
for some $`c\in C`$ simply append $`b,c`$. Otherwise we use a short row.
At an anchored target the first low observation about anchoring gives
an actual triple of bounded unconditional classes to use as anchor.
Its top sum is at most 75000. The four required tops can total any
value between 25000 and 100000, and the actual triple gives the required
digit sums. At an unanchored target, divide as before for $`y-b`$. The
required total of the four tops lies between 19999 and 100002. The
extra test holds since

```math
N-(y-b)=b+(N-y)
```

cannot be a sum of four terms avoiding $`b`$, by uniqueness already
proved. Thus a version exists in either case.

**Omission.** Eight terms avoiding $`b`$ summing to $`N`$ would contain
a complete row by the guard, since the target digit $`Q/2`$ differs
from at most eight short displays by more than the carry can supply.
A complete small row is impossible even allowing mixed tops, as
$`5\cdot4202+3\cdot26010=99040<100000`$. Any other long row is excluded
by its low restriction or certificate. If a complete anchored short
version has sum $`y-b`$, the remaining four terms give $`b+(N-y)`$,
contradicting uniqueness at $`b`$ since the anchor supplies an actual
triple for $`N-y`$. If an unanchored version is complete, the second
low observation forces the remaining four positions to be anchored
short slots. The extra test forces them to complete a single anchored
version, which was just excluded.

These arguments give the required gap step once the certificates and
guards have been constructed.

## Schedules and tests

Use the [order-four certificate principle](order-four.md#digit-rules-and-bounded-certificates).
Each row requiring certificates has a list of ordinary tests, one per
candidate triple of bounded classes for each required absence. Allow
repeated classes and exclude $`b`$ only for the test of $`N-y`$.
A class specifies a position in a row **before** versions are chosen
or an old singleton. Row data include the low target, the tops, and,
where applicable, the anchor triple. The number of classes and ordinary
tests per row is bounded independently of $`u`$.

An identifier gives a partial assignment of the digit sums $`q_j`$ and
one claimed failed test per candidate. Unanchored short identifiers
also include failures for the extra candidates described next. A valid
identifier pins precisely its assigned $`q_j`$'s. Display words for slots
of the same version are identical except for the single class header.
Use one common padded word length polynomial in $`u`$, with direct access
to the identifier bits and to limbs of assigned addresses and values.
All correct words satisfy bounded local conditions and encode a valid
identifier, and each accepted identifier supplies the correct words.
We give the size estimates and verification order below.

### Describing incomplete quadruples

The anchored identifiers will have padded bit length $`P=O(u)`$, with
a constant fixed before $`u`$. For every ordered quadruple of anchored
short slot classes, including repetitions, list all samples of at most
six bit positions among the $`P`$ bits. Include all assignments of the
sampled bits to the four occurrences. Keep a description exactly when,
for each row and each sampled value, its indicated positions leave a slot
of that row unused. No quartet realizing this description can be a complete
version. Conversely for any incomplete quartet, choose a distinguishing
bit per pair of distinct identifiers in a common row. At most six bits
suffice. These sampled values separate all distinct versions in that
row and leave a missing position for each. Thus the retained descriptions
cover exactly the incomplete quartets.

Write $`B'`$ for their number. We have $`B'=O(u^6)`$ since the class list
is fixed and at most 24 bit values are assigned. An unanchored identifier
must give a failed test for each description at $`N-(y-b)`$. All other
identifiers have only ordinary tests. In particular this longer list
does not change $`P`$.

### Free positions and displays

Use the following special digits above position zero.

* **Guard digits.** Extend the shorter identifiers by zeros to the
  common maximum identifier length for this selection only. For each
  sample of at most 28 bit positions use all tables selecting a free
  slot by row and sampled value. An unversioned row uses a constant
  selection within a table, allowed to vary between tables. A list of
  at most eight occurrences has at most 28 pairs. Sample a distinguishing
  bit for each pair of different versions of a common row. If no version
  is complete, the table can choose an absent position for each. This
  gives the guard asserted above, using the prescribed nonfree displays.
* **Reading digits for triples.** For each ordinary candidate triple take
  selections making its three slots nonfree, independently of identifiers.
  This is possible since all rows have at least four positions.
* **Reading digits for quadruples.** For each retained description use
  a selection depending on the row and the six or fewer sampled bits,
  choosing a missing position for each prescribed combination. Fill out
  the rest of the table by choosing the first slot. Use the least missing
  slot when a prescribed combination admits several. Unversioned
  selections ignore the bit values. Every quadruple with the joint
  multiset of indicated class headers and sampled values is then nonfree
  at all of this description's reading digits.

For each such triple or quadruple with $`k`$ versioned occurrences,
reserve a separate reading digit for each monomial of degree 1 through
$`k`$ in the symbols of a word, including repeated indices and pure powers.
At that digit a nonfree versioned slot displays 1000 times the monomial
in its own word, a nonfree unversioned slot zero. These displays are
below $`Q/100`$ for large $`u`$. With $`k=0`$ no such readings are needed.
An old singleton always has zero digits. Pinning affects only a selected
free digit and leaves all displays unchanged.

### Two schedules of resets

Partition the digit positions starting from zero into blocks of 21.
In the first twenty positions of each block cycle the free slot through
each row by length, independently of identifier. All nonfree displays
here are zero. These are the ordinary resets. For a triple there is a
simultaneous ordinary reset in every five consecutive digits. Indeed
twenty is divisible by four and five. Skipping the last positions of
the blocks, any four consecutive ordinary resets leave at least one
position unused by the three slots.

Group the last positions of blocks into periods of $`B'+1`$ such positions.
Use the first $`B'`$ of them in order for one special reset for each
description. At that reset use the description's free selection with
all nonfree displays zero. Use the remaining position for the next guard
or reading digit, filling unused positions with a fixed guard. Apply the
same schedules on any partial final period. For a quadruple matching
a specific description there is a simultaneous reset of that description
within any

```math
r=21(B'+1)
```

consecutive digits. The total number of required guard and reading
digits, times this spacing, will be polynomial in $`u`$, hence fits in
$`L=2^u`$ for large $`u`$.

These rules are fixed before deciding which identifiers are accepted.
For example the free positions of the unconditional slots in an anchor
are computable from the schedule alone.

## Refuting one candidate

### Carries

Use the [integer carry test](order-four.md#checking-one-candidate-pair)
with the following constants. Write $`z,a`$ for the totals of low
representatives and tops in the row being tested and $`z',a'`$ for
the totals in the candidate. The candidate has three or four digits
$`d_{ij}`$ at each position $`j`$. In the long-row test the required sum is
$`N-y`$ and in the additional test on an unanchored short row it is
$`N-(y-b)`$. In both cases use

```math
a_\star=100000-a-a',\qquad
 e_j=Q/2-q_j+\mathbf 1_{j=0}(n_0-z-z')/m.
```

For a short-row test at a mark $`c`$ the sum is $`y-b-c`$ and we use

```math
a_\star=a-a',\qquad
 e_j=q_j+\mathbf 1_{j=0}(z-c-z')/m.
```

A nonintegral low correction refutes the candidate immediately.
Otherwise equality of the candidate sum is equivalent to the existence
of integer carries with

```math
c_0=0,\qquad c_j+\sum_i d_{ij}-e_j=Q c_{j+1},\qquad c_L=a_\star.
```

Necessity follows by successive division, and sufficiency by summation.
Every carry has absolute value at most 100 by induction since each
$`|d_{ij}|<4Q`$ and $`|e_j|<6Q`$. Reject $`|a_\star|>100`$.

For an ordinary test split the carry path only at its guaranteed
simultaneous ordinary resets. For a quadruple description split it
only at the special resets for that description, conditional on a
match of headers and sampled bits. At a splitting reset all candidate
digits are zero, so $`c_j\equiv e_j\pmod Q`$ fixes the incoming carry
uniquely within the bound. This fixes the outgoing carry too. Failure
of either bound or congruence is a local refutation. Include intervals
at both ends and require equality of prescribed carries at an empty
interval, including adjacent resets or a reset at the first or last
digit.

Between the splitting resets use the actual selections and displays
at **every** internal digit, including resets designated for other
descriptions. Ordinary intervals have at most four internal digits
and special intervals fewer than $`r`$. For specified words, the allowed
digit of each candidate slot is a singleton or a full interval of
integers. This holds for a free slot of an anchored version too, by the
independence and interval property of its three unconditional slots.
Starting from the prescribed incoming carry, propagate the set of possible
next carries in $`[-100,100]`$, using the displayed equation and addition
of integer intervals. The last set must contain the prescribed outgoing
carry. These tests suffice because the paths concatenate and each slot
admits the independent choices of its digits.

For a claimed failure specify any relevant pin indices in the candidate
identifiers. Check the active flags, addresses and values by index.
Compute other displays within a version by changing its header to the
appropriate slot. When no pin index is supplied for a free slot, allow
its whole unpinned interval. Failure even with this enlargement is sound.
For completeness one may include all pins in the indicated interval.

### Joint recovery of the words

At the reading digits for this candidate, a required sum $`S`$ of
monomial values must satisfy

```math
|1000 S-e_j-Qc_{j+1}|\le100 .
```

There is at most one possibility since $`0\le1000 S<Q/10`$ and the
spacing is 1000. Enumerate the bounded choices of $`c_{j+1}`$.
An impossible reading gives an immediate local failure.

For $`1\le k\le4`$ versioned words and any specified set of $`p`$ symbol
positions, the readings of monomials of positive degree at most $`k`$
on these positions uniquely determine the multiset of the $`k`$
restricted words. Indeed encode each restriction in a fixed order as
a nonnegative integer in base $`2^u`$. The multinomial theorem supplies
the first $`k`$ power sums of the integers. Newton's identities then give
their monic polynomial. Recover the roots with multiplicities, decode
the symbols, and check the range and every requested monomial equation.
Reject failed divisibility, invalid roots or inconsistent readings.

For details on time, the polynomial has degree at most four and the
integer encodings have at most $`pu`$ bits. When the roots $`v_i`$ have
the required form, an integer $`d`$ is at most their minimum exactly when
all coefficients of

```math
\prod_i (X+v_i-d)
```

are nonnegative. The forward implication follows by multiplication,
and a smaller root would give a positive zero of this polynomial.
Compute these coefficients from the recovered polynomial by substitution.
Binary search in $`[0,2^{pu}-1]`$ for the smallest root, verify it and
divide it out. Repeat through the multiplicities. This takes polynomial
time in $`p,u`$, and rechecking the entire decoded multiset also handles
malformed data. For $`k=0`$ use just the fixed classes.

Always recover jointly the header and all sample bits needed for the
description. Verify equality of the **multiset of pairs**

```math
(\text{class header},\ \text{sampled bit string}),
```

including repetitions, with that requested by the description. For a
triple use empty bit strings. Unversioned classes, if present, are
known separately. Checking these two multisets separately by field
would lose the association of bits to slots.

### Soundness and completeness of local witnesses

A refutation can show a failed reading or decoding, a header or sample
mismatch, a failed local condition of a word, or a failed carry test.
A check requests one joint restriction containing all the symbols it
uses. This includes selector bits, displays, pin fields and header data.
For tests requiring a matching of words to individual occurrences,
try **all** permutations compatible with the required header and
sample data. There are at most $`4!`$. A failure must hold for every
compatible matching. The witness can include pin indices for every
possible matching. One convenient format lists, per internal digit,
up to 24 candidate indices and their fields per occurrence. With the
joint restriction in hand, for each matching only use indices verified
as active pins at that address in the matched word. All other free digits
retain their full intervals. This handles ties without needing a global
ordering of the words.

These tests are sound. An actual tuple gives the required readings,
recovers its joint restrictions, respects all word conditions and has
a carry path even with the true pins imposed. The matching realized by
the tuple is among those tried. A failed local word condition is checked
on the relevant word and its own header, including consistency of the
row input and identifier. It cannot arise from a valid word.

We explain why these tests also suffice even when the individual symbols
do not at first distinguish all the words. Suppose no local failure is
available. Successful decodings on subsets agree on their overlaps
as multisets, since the smaller multiset is uniquely determined by the
readings on those positions. When $`k>0`$ start with the header and any
required sample positions. Adjoin a pivot position whenever it increases
the number of distinct restricted words. This stops after at most
$`k-1`$ additions. Include the initial positions among the pivots.
For $`k=0`$ skip this recovery and use the fixed digit sets directly. This argument only shows
existence of a small set of positions for a witness. The validator never
searches the whole word.

For each pivot class the symbol at any one more position is now unique,
including when the pivot class has multiplicity greater than one.
Thus the assignments give whole words. On any query containing the
pivots, each decoded word has the required individual symbols since the
restriction to the pivots and any one more position is forced. Applying
this to the pivots together with the positions of one monomial proves
all the readings globally. Including the pivots in a header, sample or
local word check now verifies the corresponding condition globally as
well. If any of these restrictions could not be decoded, the failing
decoding itself would be a refutation.

For a carry interval include the pivots and the symbols needed at all its
internal digits. In particular include the fields of all actual relevant
pins for each possible matching. Words still identical on the pivots are
identical everywhere. For words with the same requested header and sample
but different identifiers the sum of their allowed digit sets is symmetric
under permutation. Hence a truly impossible interval fails for every
matching with these pins supplied. With no refutation, the global words
therefore give feasible paths on every interval. Concatenating them
produces the required tuple, a contradiction if it was absent. The
budgets below allow the union of the pivots and the positions required
for each individual check.

## Size estimates and the order of choices

The following deliberately generous bounds exhibit a consistent choice
of parameters. They are existence estimates. The sets in the proof can
be extremely large even before choosing $`u`$.

First fix all the low data, classes and top ranges. Let $`F`$ be the maximum
number of ordinary tests in a single row, counting each required mark
separately. This is independent of the identifier lengths.

For an ordinary refutation allow a joint restriction to $`10^5`$ symbol
positions. For a special refutation allow $`10^5(r+1)`$ positions.
To check these allowances, one internal digit uses fewer than 500
symbols per occurrence. There are at most 28 selector bits. Each of
up to four other displays uses at most four symbols. For each of
24 candidate pin indices allow 16 symbols, an active flag, an address,
a sign and 13 value limbs in base $`2^u`$. Headers and sampled bits take
at most seven more symbols per occurrence, and the joint restriction
also allows three pivots. There are at most four occurrences and at
most four internal digits in an ordinary interval. The local checks
of individual machine transitions below need at most ten symbols.
These bounds leave room to include all auxiliary positions together
in a single decoding.

On $`p`$ positions there are at most $`(p+4)^4`$ monomials to read. A
single test also reads the corresponding internal digit sums and the
two interval boundaries where applicable. Thus we may allow

```math
J=10^{24}
```

queried digit sums per ordinary refutation and $`J(r+1)^4`$ per special
refutation. A malformed proposed test, a missing symbol needed for a
check, or an unavailable digit assignment cannot act as a witness.

Use $`K=J(F+1)`$ assignments for an anchored or versioned long identifier.
Pad each such identifier to

```math
P=10^{30}(F+1)u
```

bits. This suffices for large $`u`$. An assignment takes fewer than
$`100u`$ bits, including address, sign, value and active flag. A failed
ordinary test uses fewer than $`10^8`$ fields of $`u`$ bits to name its
at most $`10^5`$ symbol positions, relevant check and
interval indices, the pin indices above and any ordering data. The
queried monomial addresses are computed from those positions. Positions
in a polynomial-length word and all pin indices eventually fit in
$`u`$ bits. All padding is canonical.

This fixes the incomplete-quadruple descriptions and hence
$`B'=O(u^6)`$ and $`r=O(u^6)`$, with constants depending on the finite
data. In an unanchored identifier the required number of assignments is
at most

```math
FJ+B'J(r+1)^4=O(u^{30}).
```

Allow $`u^{32}`$ assignments and pad the identifier to $`u^{35}`$ bits
for sufficiently large $`u`$. The analogues of the test descriptions
use fewer than $`10^8(r+1)`$ fields per special test. The assignments
take $`O(u^{33})`$ bits and the special descriptions $`O(u^{13})`$ bits,
both within the stated budget. Use zeros beyond the shorter identifier
length where a common length is required. Only the actual $`P`$ positions
of anchored identifiers enter the list of special descriptions.

Here the distinction between identifier length and word length is
essential. The longer identifiers are tested as possible summands in
ordinary **triple** tests. Each such test still reads boundedly many
symbols by index. Only anchored identifiers enter the special tests
whose interval lengths depend on $`B'`$. This explains why the preceding
bounds do not require a larger $`P`$ after the unanchored length has been
chosen.

### Local verification

Implement the [local word checks](order-four.md#local-word-checks-and-parameter-order)
with these field sizes. More explicitly, a deterministic universal
machine takes as input a fixed verification program, the common finite
data and sizes, the row and the proposed identifier. It verifies the
format, active flags, distinct addresses, permitted values and zero
padding, and requires one valid refutation per listed candidate. Every
digit sum a check queries must be found among the supplied assignments.
A claimed failure must be an actual failed necessary condition derived
above, with all preconditions for applying that check verified.

Encode the identifier bits and copies of its field limbs directly in the
word. Give each slot a class header, with all other entries identical
within a version. Use a rectangular array of symbols for a deterministic
accepting history with time bound $`T`$ and padded halting behavior. Enforce
the initial tape, row and header agreement, limb consistency bit by bit,
the local updates, boundary cells and the accepting cell by separate
bounded checks. A machine cell can contain the finite state and head
indicator, and an update reads only the preceding three nearby cells.
The slot number itself occurs only in the header. Correct histories
exist exactly for accepted identifiers. In checking a local transition of
a decoded word the verifier reads just the specified symbols. It checks
only the common initial data, including the prescribed program, against
its own input. The candidate row and identifier on the initial tape must
agree with the decoded word's own header and identifier fields. Require
zero in every unused word cell, checking one cell at a time. The
verifier never runs a machine on a decoded word.

The time to validate an identifier is bounded by a polynomial in
$`u,\log T`$ with exponent independent of the eventual polynomial chosen
for $`T`$. In detail, the ordinary and special descriptions can all be
indexed using the padded identifier lengths already fixed. Enumerating
the $`O(u^6)`$ quadruple descriptions is allowed. The guard samples and
tables and the reading positions can be indexed directly as in the
order-four construction. The table sizes for the finite rows and up
to 28 sampled bits are independent of $`u`$. The number of positions
in a computation word is polynomial in $`T,u`$, so arithmetic on their
indices uses $`O(\log T+\log u)`$ bits. No iteration over the history
or over all $`2^u`$ digits is needed. The root computation uses integers
of polynomial bit length, and the carry test is a finite-state calculation
on a polynomial-length interval. Searching the supplied polynomial
list of assignments by address also takes polynomial time.

Choose $`T=u^a`$ for a sufficiently large fixed integer $`a`$ and then $`u`$
sufficiently large. All local conditions have the stated reading bounds.
The common word length is polynomial in $`u`$. So are the number of
guards, the reading positions for degree at most four, and the total
space including the reset schedule. All fit in the available $`2^u`$
positions.

Take all accepted identifiers and their actual words. If a vector of
allowed digit sums satisfies the required absences against this set,
choose one failed test for each requested candidate and include the
union of the queried digits with their true values. The estimates
allow these assignments, giving an accepted identifier for that vector.
Conversely the pins in every admitted version force exactly the digit
sums used by its refutations. The same tests still exclude the requested
sums when inputs are mixed within the version. This proves the certificate
properties and completes the gap step.

## Passing to the limit and scope

As in [the order-four limit](order-four.md#stages-and-the-limit),
visit mark number $`1+\nu_2(j)`$ after adding the $`j`$th mark. Advance
the cutoff beyond each gap and into the periodic tail. The union of
the fixed prefixes retains every achieved representation and omission
by nonnegativity. Every finite equality is tested in some prefix. Thus
each marked deletion misses infinitely many integers at order eight,
and zero padding excludes every smaller order. Such a deletion still
has order at most $`5b`$, by replacing each occurrence of $`b`$ by $`b`$
copies of one. The upper bound gives order nine for all but finitely
many marks, proving the stated value of $`S(5)`$.

If $`4A`$ were cofinite, fix $`b`$ and five other distinct marks $`c`$ and
take a sufficiently large gap $`N`$ for $`b`$. Every $`N-c`$ has a four-term
representation using $`b`$, since without it we could append $`c,0,0,0`$
to contradict the gap. Hence $`N-b`$ has a four-term representation
using each of the five marks in turn, contrary to uniqueness. This
also excludes lower orders by padding. The basis has least order five.

This is a written proof. The [earlier Lean work](https://github.com/1337isnot1337/solved-conjectures/tree/64537da6f4f1775cf15103f796d43510b8627a85/results/grekos-order-growth)
covers the cyclic lemma and general upper bound. The [conditional Lean proof](order-four.md#verification-and-scope)
includes the general marking step, the limit and the exact comparison at
order five assuming `GrekosExact.GapExtension 5`. The proof of this gap
operation is written. The argument that one side
must be safe uses the fact that six terms leave only one position
outside a full long row. For $`h=6`$ there can be two such positions,
so this particular argument does not give the general formula.

Clear1nsight used OpenAI Codex for the proof and separate checks of the
low groups, the anchor choices, the interval tests and the query counts.
The reviews checked repeated slot labels, all compatible permutations
in the pin tests and the order in which the polynomial bounds are fixed.
