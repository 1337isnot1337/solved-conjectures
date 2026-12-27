# The exact typical order at four

**Theorem.** There is a set $`A\subseteq\mathbb N_0`$ of least order four
with infinitely many elements $`b`$ such that $`A\setminus\{b\}`$ is still
a basis and $`6(A\setminus\{b\})`$ misses infinitely many integers.
Consequently $`S(4)=7`$.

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
[order-growth bounds](https://github.com/1337isnot1337/solved-conjectures/tree/64537da6f4f1775cf15103f796d43510b8627a85/results/grekos-order-growth)
give $`6\le S(4)\le7`$. We prove the lower bound seven here. The formula
in general is a separate question in [issue 1620](https://github.com/1337isnot1337/solved-conjectures/issues/1620).

## Strategy and credit

We call a distinguished element a mark. At every mark $`c`$ we protect
uniqueness in triples, meaning

```math
c+u+v=w_1+w_2+w_3\quad\Longrightarrow\quad c\in\{w_1,w_2,w_3\}.
```

This determines the multiplicity of $`c`$ in any triple with a given sum,
by cancellation and padding with zeros. All marks are positive and zero is always available.

At a step devoted to $`b`$, choose a large integer $`N`$ to omit after
removing $`b`$. To represent an integer $`y`$ by four terms there are
three possibilities.

1. If $`N-y`$ has no pair avoiding $`b`$, we can use a four-slot row.
2. If $`N-y`$ has such a pair, use $`b`$ and a row of three slots.
   To preserve uniqueness in this choice, we require their sum $`y-b`$
   to avoid every $`c+2A`$ for marks $`c`$.
3. If one of those tests fails, $`y=b+c+u+v`$ is already represented.

The sets used in these tests are themselves built out of the rows. We
give finite descriptions of versions of a row. Each version supplies
many targets and certifies its tests for **all** sums obtained by
mixing its slots. When a three-slot row might meet a complementary
triple, we arrange that $`N-y`$ really does have a pair avoiding $`b`$
for all those sums. This last precaution turns a putative representation
of $`N`$ into a forbidden triple collision.

This builds on Cinna Davis's work on the
[order-growth construction](https://github.com/1337isnot1337/solved-conjectures/blob/64537da6f4f1775cf15103f796d43510b8627a85/results/grekos-order-growth/blocks.md)
and the earlier [single-mark](finite-extension.md) and
[several-mark](several-marks.md) cyclic extensions in this directory.
The [proposed all-orders finite extension in issue 1620](https://github.com/1337isnot1337/solved-conjectures/issues/1620#issuecomment-7717163187)
identifies the importance of a complete special row in a representation
of $`N-2b`$. At order four this accounts for all four terms. The
[complete-row technique](https://github.com/mk03133-netizen/grekos-typical-order/blob/17d1c7818838ac4a7ff45554522099d06ba88e7d/PAPER.md#forcing-a-complete-row)
also appears in the concurrent work of mk03133-netizen, as credited in
the [order-growth review](https://github.com/1337isnot1337/solved-conjectures/blob/64537da6f4f1775cf15103f796d43510b8627a85/results/grekos-order-growth/REVIEW.md).
Here redundant periods handle the old integer prefix. Separate digit
rules handle the passage from cyclic sums to integer sums, including
carries and all intermediate sizes of the target.

## Stages and the limit

At a stage we have a finite prefix through a cutoff, including $`0,1`$
and all marks introduced so far. Every mark is greater than one. Above the cutoff take every integer
whose residue modulo a period $`d`$ belongs to an ordinary set $`P`$.
Require $`0\in P`$, $`4P`$ full modulo $`d`$, uniqueness at all marks and
four-term coverage of all nonnegative integers. Start with $`\mathbb N_0`$
and no marks, taking the initial cutoff at least one.

Each step adds one mark and then makes a gap at a chosen mark. Both
operations leave membership through the previous cutoff unchanged.
After making the gap advance the cutoff beyond it and far enough that
the new tail is exactly periodic above the cutoff. Use the mark of
index $`1+\nu_2(j)`$ at step $`j\ge1`$, where $`\nu_2`$ is the exponent of two.
This index is at most $`j`$ and each mark is used infinitely often.

Given the two operations below, take the union of the fixed prefixes.
Nonnegativity makes every representation and every omission permanent
once its target lies in a fixed prefix. Every finite equality lies in
some prefix, so uniqueness also persists. A marked deletion leaves
a basis, since replacing $`b`$ by $`b`$ copies of one and padding with zeros
gives order at most $`4b`$. As zero remains, the omissions at order six
exclude all smaller orders too. The existing upper bound therefore gives
order seven for all but finitely many of the marks and limit superior
exactly seven.

To see that the basis has least order four, suppose $`3A`$ were cofinite. Fix $`b`$ and four other
distinct marks. For a sufficiently large gap $`N`$ at $`b`$, each of those
other marks $`c`$ has $`N-c\in3A`$. The triple must include $`b`$, since
otherwise appending $`c,0,0`$ contradicts the gap. Thus $`N-b`$ has a triple
using each of the four marks in turn. Uniqueness would force a single
triple to contain all four. This is impossible. Padding by zeros also
rules out orders one and two.

## Adding a mark

This operation works at every order $`h\ge3`$. Replace four-term
coverage in the stage conditions by $`h`$-term coverage, and protect
each mark in sums of $`h-1`$ terms. Write $`d`$ for the period and
$`T`$ for the cutoff, and suppose that $`0\in P`$ and $`hP`$ is full
modulo $`d`$. Use the [cyclic lemma](https://github.com/1337isnot1337/solved-conjectures/blob/64537da6f4f1775cf15103f796d43510b8627a85/results/grekos-order-growth/cover.md)
at parameter $`h+1`$, also available as
[GrekosOrderGrowth.cyclic](https://github.com/1337isnot1337/solved-conjectures/blob/64537da6f4f1775cf15103f796d43510b8627a85/lean/Conjectures/GrekosOrderGrowth/Cyclic.lean#L431-L435).
It supplies a modulus $`M>8(h+1)`$ and a set $`B`$ of residues with

```math
0\in B,\qquad hB=\mathbb Z/M\mathbb Z,\qquad
 ((h-1)B-(h-1)B)\cap[2(h+1),6(h+1)]=\varnothing.
```

Choose a multiple $`X`$ of $`d`$ greater than $`h(T+d)`$. Write
$`L=4h(h-1)`$. At the places $`XM^j`$ for $`0\le j<L`$, impose on ordinary
terms the extra condition that all but at most two digits belong to
$`B`$. Here the digit of $`x`$ at place $`V`$ is
$`\lfloor x/V\rfloor\bmod M`$. Keep the old prefix, where these digits
are all zero. Add a mark $`a`$ divisible by $`X`$ with digit

```math
D_r=\left\lfloor\frac{4(h+1)}r\right\rfloor
\qquad\text{at every }j\text{ with }4h(r-1)\le j<4hr
\quad(1\le r\le h-1).
```

Take all higher digits zero. At order four the three bands have
digits $`20,10,6`$, respectively. Since $`a\ge X`$ and its old ordinary
residue is zero, it was already in the old tail. The restricted
ordinary set has period $`XM^L`$ and still contains zero.

Below $`X`$ every former representation persists. To solve modulo
$`XM^i`$, first choose $`h`$ ordinary residues modulo $`d`$ and adjust one
by a multiple of $`d`$ to solve modulo $`X`$. Pass through the first
$`i`$ digits successively. At place $`V=XM^j`$ take representatives below
$`V`$, subtract their sum from the target, divide by $`V`$ and represent
the result modulo $`M`$ by $`h`$ digits in $`B`$. Adding the corresponding
multiples of $`V`$ gives the next lift. Taking $`i=L`$ shows that the
new ordinary residues cover the full period in $`h`$ summands.

For $`x\ge X`$ use the largest $`i\in\{1,\ldots,L\}`$ with $`2hXM^i\le x`$,
if any. Lift the $`h`$ residues for $`x`$ to $`(T,T+XM^i]`$ and add the
remaining nonnegative multiple of $`XM^i`$ to one term. When $`i<L`$,
each term is at most $`x<2hXM^{i+1}<XM^{i+2}`$, leaving at most two
possible exceptional digits. If no such $`i`$ exists, lift on the old
period into $`(T,T+d]`$ and add the remaining multiple of $`d`$ to one
term. This works since $`X>h(T+d)`$ and $`x<2hXM<XM^2`$.

Old protections persist by inclusion. Suppose an $`(h-1)`$-term sum with
$`r`$ copies of $`a`$ equals one avoiding $`a`$. Look in band $`r`$.
The other terms spoil at most $`2(2h-2-r)<4h`$ places. At an unspoiled
place subtract the two sums of lower remainders. By equality this
difference is divisible by the place value and the quotient has
absolute value at most $`h-1`$. A difference of sums of at most $`h-1`$
digits of $`B`$ on each side therefore equals $`rD_r`$ up to this carry
modulo $`M`$. But
$`4(h+1)-r<rD_r\le4(h+1)`$, so every such value is in
$`[2(h+1),6(h+1)]`$. Padding the digit sums with zeros contradicts
the cyclic lemma. Take the new cutoff to be $`a`$.

## Preparing a gap at a chosen mark

Fix $`b\in C`$. We first construct several independent groups with
small labelled sums. The short rows in one group will refer only to
the preceding group's representations. These finite data will later
be used to decide which integer sums need a certificate.

### Controlling incomplete rows

We recall and prove the device used in [the finite extension](finite-extension.md),
a variant of [Haight–Ruzsa](https://arxiv.org/abs/1604.03015).
There are finitely many types, each with three or four ordered slots.
On a new finite cyclic group $`H`$ one can choose functions
$`f_{a,j}:H\to H`$ with $`\sum_j f_{a,j}(z)=z`$ for every type $`a`$.
Given any finite list of integer constants, arrange that any signed sum
of at most six outputs equal to a listed constant satisfies at least one
of these alternatives.

* There are occurrences of the same sign covering all slots of some type,
  possibly at different inputs.
* Signed counts balance at each type and slot after forgetting the inputs.

The following construction gives a product of distinct prime factors, all
above any prescribed bound.
Require each characteristic to exceed 20.
Collect an equation as integer coefficients of triples $`(a,z,j)`$ and
define support size as the number of pairs $`(a,z)`$ with a nonzero
coefficient vector, after cancellation. For an equation failing both
alternatives every nonzero such vector is nonconstant modulo each prime.
Indeed a nonzero constant vector would include every slot of one sign.
Failure of both alternatives persists after projecting inputs and
cancelling, since signed counts by type and slot are unchanged and no
new occupied slots of a given sign can appear.

Start with arbitrary functions summing to the input on one field.
Inductively suppose support sizes below $`k`$ have been handled. For
each possible old pattern of size $`k`$ failing both alternatives and
each listed constant $`d`$, add a separate field, retaining the old
functions on old coordinates. In this field prescribe above each old
pair a vector of outputs $`vZ+w`$ for the new input coordinate $`Z`$,
with $`\sum v_j=1`$, $`\sum w_j=0`$. For a supported old pair with
coefficient vector $`q`$ also impose $`q\cdot v=0`$, $`q\cdot w=0`$, except
at one supported pair where $`q\cdot w=d+1`$. These are consistent since
$`q`$ and the all-ones vector are independent. If a pattern of support at
most $`k`$ in the extended group projects with smaller support than $`k`$, it is excluded
already. Otherwise projection is injective on its supported pairs, so
this new coordinate gives $`d+1`$ in place of $`d`$. This proves the device
through $`k=6`$. The Chinese remainder theorem makes the product cyclic.

### Three low layers

Fix a finite prefix $`E`$ containing the marks $`C`$, with uniqueness in
triples at each mark, and fix $`b\in C`$. Write $`R`$ for an integer greater
than $`4\max E`$, and $`n=2b+R`$. Take an initial prime sufficiently large
that equality of sums of up to three elements of $`E`$ cannot wrap and
$`R\notin4E`$ even after reduction. We keep fixed integers by their
ordinary reductions in every factor.

We construct groups $`G_0,G_1,G_2`$ by adding one factor from the
device at each step, starting over the initial prime. Write $`A_k`$ for
the available elements of $`G_k`$, and $`D_k=A_k\setminus\{b\}`$. At each
step a type records a target $`y`$ in the preceding group and the length.
We select a single ordered representation on that group for each type.
A long type has four slots summing to $`y`$ and a short type has three
slots summing to $`y-b`$. Above it keep these preceding coordinates
slot by slot and use the device to give every lift of that sum.
Concretely for the new target $`(y,z)`$ the new input to the device is
$`z`$ for a long type or $`z-b`$ for a short type. Include all such labelled
outputs together with $`E`$ in $`A_k`$. Take the constants of the device
to contain zero and all signed combinations of at most ten terms
from $`E\cup\{R,n\}`$, with repetitions. Every output differs from every
member of $`E`$, by the single-output test. The zero-constant test on a
difference forces equal outputs to have the same type and position.
Outputs of that type and position have identical preceding coordinates
even at different inputs. We always keep a label for each occurrence.

At layer 0 take both lengths at every target on the initial prime,
splitting the target sums there arbitrarily. At layer $`k=1,2`$ use
the long type at every target $`y`$ of $`G_{k-1}`$, but include the short
type only when $`n-y\in2D_{k-1}`$. For either length use the corresponding
ordered output representation from the preceding layer. This is possible
at layer 1 by construction and at layer 2 because projection sends
$`D_1`$ into $`D_0`$. Indeed a new output projects to an output of the
preceding layer, and fixed terms project to themselves. In particular
only a mark itself projects to that mark. In $`G_2`$ we now have an
ordinary four-slot representation at every target $`x`$, and a short
representation of $`x-b`$ whenever $`n-x\in2D_2`$.

We record the precise restrictions on equations.

1. For every $`c\in C`$ a pair $`c+e`$ cannot equal a pair avoiding $`c`$
   in $`A_0`$. A relation involving outputs forces balance by the device
   since neither side has three slots. Project to the initial prime and
   cancel a common output of the same type and position. This would give
   another fixed term equal to $`c`$. Without outputs use uniqueness on
   $`E`$ by padding. The pair assertion passes to $`A_1`$ and $`A_2`$ by
   projection.
2. Any four occurrences in $`A_1`$ summing to $`R`$ are a complete long
   type whose target in $`G_0`$ is $`R`$. Not all can be fixed. With outputs,
   a complete type is necessary by positivity. If a complete short type
   of target $`y`$ occurs with another term projecting to $`e`$, then
   $`y-b+e=R`$ in $`G_0`$, hence $`n-y=b+e\in2D_0`$, contradicting 1.
   A long type therefore accounts for all four terms, as claimed.
3. For $`c\in C`$ in $`A_2`$, an equality $`c+u+v=w_1+w_2+w_3`$ with no
   $`c`$ on the right forces the three right occurrences to be the three
   slots of one short type, and neither left occurrence can be of this
   type. All-fixed cases are impossible by the hypothesis on $`E`$. In
   all other cases balance at the last factor would allow cancellation
   of a common slot after projection to $`G_1`$, violating 1. A full type
   is necessary and can fit only on the right with three slots. Any
   left slot of that type again permits cancellation on projection.
   In particular if $`c=b`$ and $`s=u+v`$, the short target in $`G_1`$ is
   $`2b+\bar s`$, so $`R-\bar s\in2D_1`$, with bars denoting projection
   from $`G_2`$ to $`G_1`$.

### Passing to redundant periods

Call the cutoff after adding the mark $`B_0`$. Build twelve such coprime groups
successively, also coprime to the current ordinary period. At step $`i`$ use as $`E_i`$
the **actual prefix fixed before choosing that group**, through $`B_{i-1}`$.
Retain the existing ordinary tail through some
$`B_i>4(B_{i-1}+d_i)`$, where $`d_i`$ is the product of its period and the new
group order. Beyond $`B_i`$ impose also the new ordinary restriction given
by the union of the chosen four-slot outputs. These temporary periods
need only have full fourfold sum. The final period will again include
zero. This preserves coverage.
For a target above $`B_i`$ one can solve in each period independently, lift the four terms
to $`(B_{i-1},B_{i-1}+d_i]`$, and add the residual multiple to one term.
That interval contains the needed lifts before the restriction is imposed.
Previously established uniqueness persists by inclusion.

Let $`m`$ be the product of the orders of the twelve new groups $`G_2`$.
Use $`i`$ for the location. Write $`D_{i,k}`$ for its layer $`D_k`$
and $`\bar v_i`$ for projection of $`v_i`$ from $`G_2`$ to $`G_1`$. The local choices
$`R_i,n_i`$ may depend on $`E_i`$. Write $`R,n`$ for the simultaneous residues
modulo $`m`$, with $`n=2b+R`$. Set

```math
D_* = \{v\bmod m:v_i\in D_{i,2}\text{ except at most once}\}.
```

Each old term other than $`b`$ belongs modulo $`m`$ to $`D_*`$. Indeed a term
violates a test only when it falls in the interval between the two cutoffs
at the corresponding step. At every good location the old term is a fixed
element or ordinary output, and only the mark itself can have its marked
value at that location. For old terms exclude $`(B_{i-1},B_i]`$ structurally
when calling a location good, even if a term there happens to reduce to a
member of $`D_{i,2}`$. Put $`R'=B_{12}`$. Freeze as old all present terms
through $`Z=4(R'+m)`$, using the already restricted tail beyond $`R'`$.
We may add more terms above $`R'`$ since the originally promised cutoff
precedes $`R'`$. We will retain the old terms and forget the old period.

For a residue $`x`$ put $`s=n-x`$, $`t=x-2b`$. Use the product of the ordinary
four-slot choices at every $`x`$. If $`s\in2D_*`$, also select three slots for
$`x-b`$ as follows. Whenever $`s_i\in2D_{i,2}`$ use the local short choice.
There are at most two remaining locations, by taking a witnessing pair.
At each such location use arbitrary ordinary entries in two positions and
solve freely in the third, using position 1 for the possible defect at the
first such location, 2 at the second. Position 3 never has a defect.
At every good coordinate a new term avoids all mark values. Exclude both
possible arbitrary row locations in tests involving slot types. In counting
membership defects of an individual term only its freely solved location
need be excluded, as the other entries were chosen ordinary.

Here are three consequences used later.

* Every new ordinary output belongs to $`D_*`$, as does every new short
  output. At every location with a prescribed local short slot,
  it projects to a short slot in $`G_1`$. An ordinary slot chosen when
  $`s\in 2D_*`$ projects in $`G_1`$ to a long type whose target in $`G_0`$
  differs from the local $`R_i`$ at all but at most two locations. Indeed at each
  location with $`s_i\in2D_{i,2}`$, projection of $`x_i`$ to $`R_i`$ in $`G_0`$ would
  give a representation of $`2b`$ avoiding $`b`$ there.
* With $`s\in2D_*`$ call $`x`$ **competing** when
  $`\bar t_i\in 2D_{i,1}`$ except possibly at five locations. In that case
  at least $`12-5-2=5`$ locations have both a pair for $`\bar t_i`$ and
  both members of any given actual pair avoiding $`b`$ for $`s`$ in
  $`D_{i,2}`$. Append the former pair to the projections of the latter.
  By 2 in $`G_1`$ these four occurrences form a long type of target $`R_i`$
  in $`G_0`$. For each actual slot, at least $`5-2=3`$ of those locations
  remain after excluding its own two possible exceptions in the first
  observation. It follows that neither member can come from a short row
  or from a long row selected subject to the pair condition on its own
  complement. Thus both terms must have unconditional labels. In fact
  a fixed label from $`E_i`$ is impossible at each of the five locations
  by the complete long type condition.
* Suppose $`s\in2D_*`$ and $`b+s`$ is represented modulo $`m`$ by a triple of
  actual terms avoiding $`b`$. Wherever the two entries witnessing $`s`$
  and the three terms of the triple all belong to $`D_{i,2}`$, assertion 3
  with $`c=b`$ gives $`\bar t_i=\bar R_i-\bar s_i\in 2D_{i,1}`$ directly. There
  are at most five defects overall. Consequently this is a competing
  residue.

The allowance of five exceptions in the competing test lets us use
these two representations even if their defects occur at different
locations.

## Integer classes and their ranges

In this step $`A`$ denotes the full set of terms to be constructed, including
the retained old terms. Choose $`u`$ sufficiently large after the low choices
and put
$`L_*=2^u`$, $`Q=2^{12u}`$, $`H=mQ^{L_*}`$. Use the integer gap

```math
N=n_0+100000H + m\sum_{j\lt L_*}(Q/2)Q^j,
 \qquad 0\le n_0\lt m,\quad n_0\equiv n\pmod m.
```

In particular $`100000H\le N<100002H`$. A class of individual terms has
the shape

```math
z+aH + m\sum_{j\lt L_*} d_j Q^j.
```

Here $`0\le z\le Z`$ is fixed, $`a`$ is fixed, and the digits are independent
once the class and any version are fixed. An integer can occur under more
than one label or digit expansion. Choose one such description per
occurrence in any equation, retaining the corresponding low slot labels.
Include each old term as a singleton with all digits and $`a`$ zero.
In a slot call $`a`$ its top. Pair tests use only bounded classes, treating
each possible top separately. The number of such classes before assigning
versions is finite and independent of $`u`$.

At each digit one slot of each row is free. Other slots have prescribed
digits. A row means a low residue choice, its ordered slots and the
specified top integers of the slots, along with an anchor if called for.
For a row with versions, the free choices and displays can also depend on
the version. At a coordinate with no pinning the free digit takes whatever
values give the allowed sum $`q_j`$ of the slot digits **before carrying**.
If the other displays are $`d_{ij}`$ this free digit is
$`q_j-\sum_i d_{ij}`$, using integer subtraction. When a version pins
$`q_j`$ the free digit must use that prescribed sum. A complete row of one
version, even mixing different permitted inputs, gives a vector of allowed
sums respecting the pins. All slots of an allowed version can supply every such vector.

In each family below include every
allowed choice of the tops. For a bounded slot of a mixed small and very
large row, set all other tops to zero when listing its class. This
leaves the slot unchanged because the digit permissions of these rows
are independent of all tops. As before $`x`$ is the low residue modulo $`m`$
to be represented by four terms, $`s=n-x`$ and $`t=x-2b`$.

**Small and very large terms.** For every $`x`$ use the ordinary four slots,
represented by $`z`$ in $`(R',R'+m]`$. Give every slot top $`a\in[0,5500]`$,
nonfree digits zero, and free digits in $`[0,Q-1]`$. These choices have no
versions. Also allow every such slot at every $`a\ge110000`$, with the same
digit permissions. For these rows use a single selection of the free slot
independent of the tops. Each bounded term here is at most $`5502H`$.
These rows cover all integers $`y\in[Z,20000H]`$ and $`y\ge120000H`$.
Indeed subtract the sum of the four representatives in the row for $`y`$
and divide by $`m`$. Assign the base $`Q`$ digits below $`Q^{L_*}`$ to the
free positions and divide the top quotient among the four slots. In the
large range give it all to one slot.

Also include $`aH`$ itself for every $`a\ge110000`$, with all digits zero.
It has the fixed low label $`0\in E_i`$ at every location. It obeys every
low restriction for a fixed unmarked term. Together these large lifts
give a tail of period $`H`$ whose ordinary residue set contains zero and
has full fourfold sum modulo $`H`$ by the same digit assignment. All the
other terms below are bounded.

**Other four-slot rows.** Use the ordinary slots with $`z\in[0,m)`$ and
each top in $`[1000,31000]`$. Allow $`0\le q_j<Q`$. When $`s\notin 2D_*`$,
use no versions and zero nonfree digits. When $`s\in 2D_*`$, require a
version certifying, for the integer $`y`$ formed by this row,

```math
N-y\notin 2(A\setminus\{b\}).
```

The certificate construction below gives these versions by a finite
local rule. Its validator never queries membership in $`A`$.

**Three-slot rows with an extra $`b`$.** For $`s\in2D_*`$ use the chosen three
slots of sum $`x-b`$ modulo $`m`$, again with $`z\in[0,m)`$ and each top in
$`[1000,35000]`$. Let $`y`$ be $`b`$ plus the sum of the three slots. Require a
version certifying

```math
y-b-c\notin 2A \qquad(c\in C).
```

At noncompeting residues use $`0\le q_j<Q`$. At competing residues we
index the rows by **all** pairs of bounded, unversioned classes avoiding
$`b`$ whose low values add to $`s`$. Allow old singletons and repeated
classes. If there is no eligible pair, include no three-slot row for
this residue. Call the chosen pair the anchor.

Denote its constants by $`z_1',z_2'`$ and tops by
$`a_1',a_2'`$. Their digit sets are $`D'_{1j},D'_{2j}`$, determined independently
of any version. Choose three tops adding to $`100000-a_1'-a_2'`$ and use

```math
q_j\in Q/2-D'_{1j}-D'_{2j}
       +\mathbf 1_{j=0}\frac{n_0-b-z_1'-z_2'-\sum_{k=1}^3 z_k}{m}.
```

The correction is an integer. Every complete version therefore gives
$`N-y`$ as an actual pair avoiding $`b`$. This remains true under mixing
because the two anchoring classes are products of independent digits.

All prescribed nonfree displays below are between 0 and $`Q/100`$, and the
bounded correction at digit zero is smaller in absolute value than $`Q/100`$
by choice of $`u`$. Thus every slot digit has absolute value below $`4Q`$ and
its whole digit contribution has absolute value below $`8H`$. All new terms
are above $`R'`$. Every bounded term is less than $`35010H`$, and the very
large terms are at least $`110000H`$. Those very large terms cannot enter a gap
representation or any of the specified pair tests, since a three-slot sum
is less than $`105030H`$ and $`N<100002H`$.

## Two properties of the digit rules

We will justify these simultaneously below.

1. A row requiring certificates has allowed versions furnishing every
   allowed vector of digit sums for which the stated absences are true.
   Conversely every complete version certifies the absences for all
   vectors it furnishes.
2. Among at most six slot occurrences which do not contain all positions of
   any one row of a common version, some guard digit above digit zero makes
   every occurrence nonfree. Here a row without versions is a single choice.
   For the small and very large terms we can group the rows regardless of
   tops. At this guard digit nonfree three-slot digits equal
   $`\lfloor Q/1000\rfloor`$ and all nonfree four-slot digits equal zero.
   Old singletons and the extra multiples of $`H`$ have zero digits.

## Coverage

Let $`20000H\le y\le120000H`$ and take $`x=y\bmod m`$. For the ordinary
four-slot choice in the second family, subtract the sum of its
representatives from $`y`$ and divide by $`m`$.
The low $`L_*`$ base $`Q`$ digits give the $`q_j`$ and the remaining
quotient lies between 19999 and 120000, so the four tops suffice.
Use these choices directly if $`s\notin2D_*`$. If $`s\in2D_*`$ but $`N-y`$
has no pair avoiding $`b`$, the four-slot certificate exists.

Suppose now that $`N-y`$ has a pair avoiding $`b`$, so $`y\le N`$.
If $`y-b-c`$ is an actual pair for some $`c\in C`$, simply append $`b,c`$.
Otherwise use the three-slot row. At noncompeting residues the same digit
division for $`y-b`$ gives a top total between 19999 and 100002. At competing
residues the low observation proves that the two actual terms for $`N-y`$
come from unversioned classes. They must be bounded. Choose them as the
anchor, using their actual digits to specify the displayed $`q_j`$.
The required top total lies between 38000 and 100000, since the unversioned
bounded tops are at most 31000. In both cases distribute the total among
three tops and apply property 1. This proves coverage. For $`y\le Z`$ the
old terms already give the promised coverage by nonnegativity.

## Uniqueness and omission

Suppose $`c+u+v=w_1+w_2+w_3`$ with the right side avoiding the mark $`c`$.
Look at one low location good for every term and avoiding all arbitrary
locations of the short rows involved. There are at most ten excluded
locations. By local fact 3 all three right slots come from new three-slot
choices. Neither left term $`u,v`$ can be a position in any of those same
global rows. Indeed the three right positions belong to one local short
type with no left position of that type. In particular a multiple $`aH`$
with $`a\ge110000`$, labelled by the fixed term zero, cannot occur on the
right. The right side is less than $`105030H`$, so neither of the other
terms is very large.

If the three right slots complete one version its pair test for $`c`$ is
violated. Otherwise the five occurrences cannot complete any one row of
one version, even disregarding signs. Apply property 2. The right side
has three nonzero guard displays against at most two such displays on
the left. Their difference cannot be canceled by the carry from the
lower places. More explicitly, after division by $`m`$ move the constant
representatives to digit zero, with bounded correction of size less than
$`Q/100`$ for large $`u`$. Each subsequent carry has absolute value at most 50
since there are at most six digits of absolute value below $`4Q`$.
The guard discrepancy is strictly between 50 and $`Q-50`$. This proves
uniqueness at every mark.

Finally suppose six terms avoiding $`b`$ sum to $`N`$. With no complete row
of one version the guard contradiction now has target digit $`Q/2`$ against
at most six displays, each at most $`Q/1000`$. A complete small row is impossible
even allowing mixed tops, since $`4\cdot5502+2\cdot35010<100000`$. For a
complete other four-slot row the remaining pair contradicts either the
low test or the certificate. For a complete three-slot row let its sum
be $`y-b`$. The remaining triple has sum $`b+N-y`$. The third low observation
forces a competing residue, so $`N-y`$ has an actual pair avoiding $`b`$ by
the anchor. This contradicts uniqueness at $`b`$ just proved.

This proves the gap step subject to the two digit properties, proved next.

## Digit rules and bounded certificates

We adapt the [local word construction](several-marks.md#local-description-of-allowed-versions).
The integer version uses signed digits in free positions, periodic resets
for carries and the option to anchor a whole version to two unconditional
classes. We explain first how to read a local witness of absence and
then why the words describing those witnesses can be checked locally.

All finite lists of possible classes, row headers, tops, and anchoring
class choices were fixed before $`u`$. The small terms with different tops
can be grouped for slot selection. The two types of absence claims use
lists of all unordered pairs of bounded slot classes, including repeats,
omitting the singleton $`b`$ only for the four-slot claims. Classes here
include the slot position and the row header before versions. When low
residues are incompatible, the corresponding impossibility is automatic.
Very large terms have already been excluded from these tests.

For every version-dependent row a version identifier gives at most $`K`$
assignments $`q_j=h`$ at distinct digits and, for each pair to be excluded,
one proposed failed test using only those assignments. The implied
addresses, digits, any pivot data and any other indices fit into bounded
numbers of $`u`$-bit fields. Use fixed length padding. The positive integer
$`K`$ will be a fixed constant independent of $`u`$. The validator also checks
that an assigned digit belongs to the allowed sum set for this row. This
uses just fixed arithmetic. In particular any dependence in the anchor
rule is on the selected slots of unconditional rows, whose selections
are specified independently of identifiers.

Each version-dependent slot has a word over $`[0,2^u)`$, padded to a common
length polynomial in $`u`$, with a header identifying its class. Different
slots of one version have the same word except for this symbol. The
identifier bits are directly accessible in the word. Correctness of a word
is a conjunction of local checks reading a bounded number of its symbols,
and a correct word exists exactly for a valid identifier. The construction
of these local checks and the order of parameter choices are detailed below.
Unversioned classes have no word.

### Scheduling the digits

In a guard digit nonfree displays have exactly the values from property 2.
To choose free positions include all samples of at most 15 identifier bit
positions and, for each sample, all tables selecting one slot in each row
based on its sampled bits. For an unversioned row the selection is constant
in the bits but can vary between tables. A list of at most six occurrences
has at most 15 pairs. In a common row
choose a distinguishing bit for every pair of distinct identifiers
in the list. A table on the resulting sample can choose a missing slot
for each version occurring in the list, provided no complete choice is
present. This proves property 2, reserving all guard digits above zero.

For every pair on any test list, reserve reading digits for all entries
$`w_i`$ and all products $`w_iw_j`$ in a word. Throughout these digits choose
the free positions independently of identifiers so that neither of the
two requested slots is free. This can be done since at most two positions
of a row of length at least three have to be avoided. A nonfree versioned
slot displays 1000 times the indicated entry or product in its own word.
A nonfree unversioned slot displays zero. These displays are below $`Q/100`$
for large $`u`$. All reading digits are above zero.

Partition the digit positions, starting at zero, into blocks of thirteen.
Use the first twelve positions of each block as resets, the thirteenth
for the next guard or reading digit, or as a filler guard. Use the same
initial resets in a final partial block. At reset positions cycle the
free slot through the three positions of every short row and through
the four positions of every long row, independently of identifiers.
A nonfree reset digit is always zero.

Every four consecutive digits contain a **simultaneous reset** for a
given pair, meaning that both slots are nonfree. Indeed after skipping
the thirteenth positions the cycles continue uninterrupted since three
and four divide twelve. Among any three consecutive reset positions
each of the two slots is free at most once. The old singletons are
always fixed. The number of guard and reading positions required is
polynomial in $`u`$ and fits in the reserved places for large $`u`$.

At any coordinate, determining the selections of a single version takes
at most 15 identifier bits. Reading displays involve at most two word
symbols. Changing positions within a version only changes the header.
If the class is unversioned, no words are needed to compute its individual
digit set. In particular the digit sets for the unconditional anchor
classes are determined by the schedule alone.

### Checking one candidate pair

The equality against the candidate pair, once the residue check has
passed, can be written

```math
\sum_{j\lt L_*}(d_j+d'_j-e_j)Q^j=a_\star Q^{L_*}.
```

Here $`d_j,d'_j`$ are the candidate digits. Write $`a,z`$ for the totals
of tops and representatives in the row under test and $`a',z'`$ for
those of the candidate pair. In the four-slot test the pair must give
$`N-y`$, so use

```math
a_\star=100000-a-a',\qquad
 e_j=Q/2-q_j+\mathbf 1_{j=0}(n_0-z-z')/m.
```

In the three-slot test the pair must give $`y-b-c`$, so use

```math
a_\star=a-a',\qquad
 e_j=q_j+\mathbf 1_{j=0}(z-c-z')/m.
```

The corrections are integers when the residue check passes. We have
$`|e_j|<6Q`$ for large $`u`$.
A solution requires carries

```math
c_0=0,\qquad c_j+d_j+d'_j-e_j=Q c_{j+1},\qquad c_{L_*}=a_\star .
```

Every carry has absolute value at most 50 by induction. These equations
are also sufficient by summation.

At any reading digit for this pair, the requested sum of entries or
products $`S`$ must satisfy

```math
|1000S-e_j-Qc_{j+1}|\le50.
```

It is recovered uniquely whenever possible, since $`0\le 1000S<Q/10`$,
the spacing is 1000, and the permitted error is at most 50. One may
enumerate the constant number of possible $`c_{j+1}`$. Failure is an
immediate local witness. With no words the requested result is zero.
With one word this reads individual symbols and products directly.
With two, write $`S_i`$ and $`T_{ij}`$ for recovered entry and product sums.
Then

```math
\Delta_i=2T_{ii}-S_i^2=(w_i-w_i')^2.
```

A negative or nonsquare result is a local failure. A positive square
$`\Delta_p`$ gives a pivot, orienting the words by $`w_p>w'_p`$, and

```math
w_i=\frac12\left(S_i+
       \frac{2T_{ip}-S_i S_p}{\sqrt{\Delta_p}}\right),
 \qquad w'_i=S_i-w_i.
```

A failed local check names any such pivot. Otherwise the equal-symbol
rule gives $`w_i=w_i'=S_i/2`$, verifying $`\Delta_i=0`$ on every symbol
used in that check. This latter rule is sound even when the two words
differ somewhere else. Always include the headers when an orientation
among the requested classes matters. Equal headers give identical
classes, so their order is immaterial. Bad divisibility, range, headers,
entry or product equations and failed local word checks are all allowed
witnesses, using the same decoding convention throughout each test.

There remains the feasibility test for a decoded pair of words. At a
simultaneous reset, $`d_j=d'_j=0`$ forces $`c_j\equiv e_j\pmod Q`$, hence a
unique possible incoming and outgoing carry. If it is impossible this is
a local failure. Between consecutive such resets, and at the two ends,
the carry conditions therefore separate into independent intervals of
at most three internal digits. Reject $`|a_\star|>50`$. The endpoints $`0,a_\star`$
are known.
Require agreement also for empty intervals, including adjacent resets or
a reset at position zero or at the last digit. Check every interval
by trying all carries from the fixed range and testing whether the
resulting requested digit sum belongs to the sum of the two individual
digit sets. Each of the latter sets is a singleton or an interval of
integers. This holds for an anchored free digit too, since the two anchor
digit sets are singletons or intervals. Bounded integer arithmetic on
endpoints suffices without scanning the base.

A claimed interval failure may use the index of a pinning assignment
for either term at any of the finitely many digits under examination.
It checks the index, explicit active flag, address and value in the identifier,
and verifies the implied digit using the displays of the other slots.
For a free position where no such index is supplied allow its entire
unpinned interval. Thus this test is sound even if an assignment was
omitted. For completeness one supplies every relevant pinning index.
The schedule of simultaneous reset positions depends only on the two
class headers, and the reset digits themselves are nonfree for both.
No scan of either identifier is required.

These are sound refutations of a candidate class pair. To see completeness
for an absent pair, first decode throughout its reading digits, using any
one positive pivot when available. If no symbol, equation, header or
word test fails, one has the actual valid words, or the fixed classes
without words. If every interval passes with the true pins included,
the paths of carries concatenate. The corresponding digit choices can
all be used together because each slot is a product of its digit sets.
This supplies the claimed pair. Consequently absence always has a failed
test.

### Local word checks and parameter order

Every single failed test just described reads an absolutely bounded number
of $`q_j`$'s, independent of $`K`$, $`u`$ and the word length. A reading of one
word symbol uses a bounded number of reading coordinates including pivot
data. Interval length and the carry range are bounded independently of all
parameters. To examine a named pin we must be able to query its address
and value in a bounded number of symbols. Store them as base $`2^u`$ limbs
alongside the directly accessible identifier bits, using a sign and fixed
padding. To check limb consistency use a separate local condition for
each bit, reading its limb and the corresponding bit. Each header fits
in one symbol for large $`u`$. The other kinds of local checks below also
read a bounded number of symbols.

For instance take $`J=100000`$ queries per failure. Each of at most three
internal digits uses at most 40 symbols per candidate word. This allows
15 selector bits, the header, an active flag, an address, a sign, 13
value limbs and six symbols for the other slots' displays. A recovered
symbol uses at most six reading digits including the pivot data. One also
needs the interval digits and reset boundaries themselves. A local
computation check below can use at most ten symbols. This leaves room
for headers, consistency tests and range checks. Let $`F`$ be the maximum
number of class pairs to exclude in any one row, counting each requested
mark separately. Set $`K=J(F+1)`$.

Implement the validator by a fixed deterministic universal
machine with its verification program and the finite low data on the
input tape. The program checks the prescribed identifier format,
padding, consistent assignments and bounds, and validates one claimed
failed test per requested class pair. A test must get every queried
$`q_j`$ from the supplied assignments. Unavailable data, malformed
descriptions, or unmet preconditions for a decoding rule cannot establish
a failure. To test a local word condition it queries the indicated
symbols of a proposed computation word and applies that single condition.
It never runs a program on a decoded identifier. In particular, a bit
of the required validator program on the initial tape can be compared
with the corresponding bit on the validator's own input tape.

For a time bound $`T`$ put the accepting computation in a rectangular
array with padded halting behavior. The initial tape, boundary cells,
each update from the adjacent three cells of the preceding time and
the final accepting state at a designated cell are checked by local
conditions. One can return the head to a fixed position before accepting.
State and head information are included in the finite cell alphabet.
The header contains the slot position separately, so the computation uses
only the common row and identifier. Initial identifier cells are checked
one bit at a time. Only the fixed program and common parameters are
compared with the validator's own input. The row and identifier of a
decoded candidate must agree with that candidate's own symbols.
Require zero padding in all unused word cells.
Check the header row against the initial row input
bit by bit as well. Each such check uses a fixed number of symbols
independent of time and identifier size. Correct deterministic histories
exist exactly for accepted identifiers. This is the same local mechanism
as in the several-mark lift.

The computation need only do integer arithmetic on fixed numbers of
$`O(u)`$-bit fields and address a bounded number of cells per query. All
slot lists and $`K`$ are constants fixed before $`u`$. The reset schedule
uses division by 13. The guard and reading positions can be indexed
directly by tuples of bit positions with padding, truth tables, symbols and
pairs of symbols, using fixed widths and sizes computed from $`u,T`$.
Products and squares for decoding and integer square root take polynomial
time in $`u`$. Even checking consistency across the list of up to $`K`$
assignments has polynomial cost. Thus the validator takes time bounded
by a polynomial in $`u,\log T`$ independent of the exponent eventually
chosen for $`T`$. Choose $`T=u^a`$ with $`a`$ sufficiently large, then $`u`$
sufficiently large. The local word and the entire schedule of special
digits then have polynomial size in $`u`$. There is no recursive invocation
or enumeration of the schedule.

Finally take all accepted identifiers with their actual words. For any
target vector satisfying all the required absences against these sets,
choose one local refutation per pair. The union of all queried digits,
with their true values, fits within $`K`$. This gives an accepted
identifier. Conversely an accepted version forces its assigned digit
sums exactly, including under mixing. The failed tests exclude the
requested pairs for every permitted extension of those digits. This proves
property 1 and completes the construction.

## Verification and scope

The [stage definitions](GrekosExactDefs.lean) make the two operations
precise. The [mark construction](GrekosExactMark.lean), including
[the digit bands](GrekosExactBands.lean), [coverage](GrekosExactCover.lean)
and [isolation of the mark](GrekosExactIsolation.lean), is proved in Lean.

The [limit proof](GrekosExactLimit.lean) visits every existing mark once
in each round after adding the new mark. This gives the same recurrence
property as the schedule above. It proves the existence of an infinite
set of protected marks, each with infinitely many omissions, **assuming**
`GrekosExact.GapExtension 4`. For any stage and any one of its marks this
hypothesis requires another stage with the same marks, the same prefix
through the old cutoff and a new six-term omission after deleting the
chosen mark, above the old cutoff and at most the new one.

The [order comparison](GrekosExactOrder.lean) embeds the resulting set
in the integers and uses `GrekosOrderGrowth.S_le`. In particular the
signature of the final theorem is

**Lean excerpt**

```lean
GrekosExact.order_of_gap_extension {h : ℕ} (hh : 3 ≤ h)
  (gap : GrekosExact.GapExtension h) :
  GrekosOrderGrowth.S h = ((2*h-1 : ℕ) : ℕ∞)
```

The argument from [preparing a gap](#preparing-a-gap-at-a-chosen-mark)
through the local validator is a **written proof** of the hypothesis
at $`h=4`$.
The separate arguments for least order and for finite order after each
marked deletion are also written. The Lean conclusion about the value
of $`S(4)`$ remains conditional. The use of complementary pairs in
the middle layer is specific to order four.

Three additional modules verify parts of the digit argument.

* [The carry lemmas](GrekosFourCarries.lean) identify signed integer
  equations with carry paths, bound the carries, and exclude both
  discrepancies used at a guard digit.
* [The reading lemmas](GrekosFourMoments.lean) recover the two words up
  to a common permutation from sums of symbols and products, including
  bounded reading errors and the case of two identical words.
* [The reset lemmas](GrekosFourResets.lean) use the cycles of lengths
  three and four in twelve of every thirteen digits. They equate
  feasibility of the signed equation with feasibility on the intervening
  intervals of at most three internal digits, including empty intervals.

These lemmas leave the construction of the classes, assignment of the
digits, local validation and assembly of the gap operation to the
written argument.

To replay from the repository root with the pinned Lean dependencies
built, run

```sh
(cd lean && lake env bash ../research/grekos-exact-order/verify_orders.sh)
```

The [order-four and order-five verification](https://github.com/1337isnot1337/solved-conjectures/blob/3eb2b56757521430e34a25329964e6349d61e387/research/grekos-exact-order/verify_orders.sh)
rebuilt nine existing modules and ten research modules from source.
It checked 31 theorem statements and their axiom reports, plus ten
additional statements. These expand the gap hypothesis over sets,
cutoffs and finite sets of marks and check special cases. The Lean 4.35.0
kernel replay passed with only `propext`, `Classical.choice` and
`Quot.sound` in the axiom reports. The [current script](verify_orders.sh)
also includes the [order-six checks](order-six.md#limit-and-scope).

As a separate arithmetic check, run

```sh
python3 research/grekos-exact-order/check_four.py
```

[This script](check_four.py) uses Python 3.10 or later with no extra
packages. It checks the 57 mark and carry combinations at orders four and five, and
all 468 reset windows. It recovers all 2,080 unordered pairs in a
small word alphabet. In 7,560 seeded tests the carry method agreed with
direct enumeration, including 4,662 rejections. It also checks mixed
anchor rows and the signs in both pair tests. These finite checks use
synthetic residues and do not construct the groups or the validator.

Clear1nsight used OpenAI Codex for the argument, separate mathematical
checks and Lean formalization. The checks focused on the interaction
of the old prefix with the twelve periods, the number of exceptional
locations, the choice of anchors, carries at both ends of the digit
string and the dependence of the query bound on the identifier size.
The preceding cyclic results and the cited sources supply the starting
lemmas. The integer gap construction is the part proposed here for review.
