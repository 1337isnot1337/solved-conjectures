# Grekos's exact typical order for $`h\ge4`$

**Proposed theorem.** For every $`h\ge4`$ there is a set $`A\subseteq\mathbb N_0`$ of least
order $`h`$ with infinitely many different $`b\in A`$ such that $`A\setminus\{b\}`$
is a basis and $`(2h-2)(A\setminus\{b\})`$ misses infinitely many integers.
Consequently

```math
 S(h)=2h-1\qquad(h\ge4).
```

Here $`jA`$ consists of all sums of exactly $`j`$ terms, with repetitions.
Write $`G(A)`$ for the least positive $`j`$ for which $`jA`$ contains all
sufficiently large integers, or infinity if no such $`j`$ exists. The
question of
[Grekos, p. 92](https://dml.cz/bitstream/handle/10338.dmlcz/120520/ActaOstrav_06-1998-1_11.pdf#page=7)
and [Plagne, Problem 4](https://gaceta.rsme.es/abrir.php?id=549#page=9)
concerns

```math
S(h)=\max_{G(A)\le h}\ \limsup_{\substack{a\to\infty\\a\in A}}
 G(A\setminus\{a\}).
```

One can allow sets of integers bounded below by translating them. The
[upper bound](https://github.com/1337isnot1337/solved-conjectures/tree/64537da6f4f1775cf15103f796d43510b8627a85/results/grekos-order-growth)
gives $`S(h)\le 2h-1`$ for $`h\ge3`$.
The
[order-three result](https://github.com/1337isnot1337/solved-conjectures/tree/d37513ffdd12be665456992cf1a10b436e4e4c93/results/grekos-typical-order)
already attains this bound at three. This note gives a uniform written proof of the
lower bound at every larger order. See
[issue 1620](https://github.com/1337isnot1337/solved-conjectures/issues/1620) for
prior work.

## Strategy and credit

Fix $`h\ge4`$ and put $`m=h-1`$ and $`p=h-2=m-1`$. A mark is a distinguished member
of the set. Protect each mark $`c`$ in $`m`$-term sums, meaning that a sum using
$`c`$ has no representation of that length avoiding $`c`$. To make a gap at $`b`$,
choose a large $`N`$ and exclude it from $`2m`$-term sums avoiding $`b`$. There are
three ways to cover $`y`$ in $`h`$ terms.

1. A long row has $`h`$ slots. To use it we must exclude $`N-y`$ from $`p`$-term
   sums avoiding $`b`$.
2. A short row has $`m`$ slots and gives $`y`$ on adding $`b`$. To protect the
   marks we must exclude every $`y-b-c`$ from $`p`$-term sums.
3. Any such sum at $`y-b-c`$ gives a direct representation on appending $`b,c`$.
   The two marks may coincide.

The slots supply sets of possible summands. A version of a row specifies sets whose
elements can be mixed independently. The absence tests must work for every such
mixture, including against other versions built by the same tests.

First work modulo a low period $`q`$. The low labels record the intended intervals
by which individual terms can later be lifted. At the next modulus $`P`$, construct
middle representatives $`v_0`$ with digits certifying absence whenever the
intervals allow a collision. The final terms have the form $`v_0+kP`$ with the
coefficient $`k`$, also called the height, in the recorded interval. Some sets of
coefficients remain sparse.

The low labels and middle digits force a putative representation of the omission to
contain two complete short versions. We restrict the lifts at every low target
which could occur in such a pair. We retain both endpoint grids at all restricted
slots. At these targets a direct tuple always contains two unrestricted full
intervals, which fill the gaps. At the other targets a direct tuple may itself be
entirely sparse. When it fails to supply the required height, a supplementary short
row covers that height. A second set of digit tests verifies its absence conditions
against all sparse opponents, including further supplementary slots.

The proof uses Cinna Davis's
[order-growth construction](https://github.com/1337isnot1337/solved-conjectures/blob/64537da6f4f1775cf15103f796d43510b8627a85/results/grekos-order-growth/blocks.md),
the
[finite proposal](https://github.com/1337isnot1337/solved-conjectures/issues/1620#issuecomment-7717163187)
and
[implementation notes](https://github.com/1337isnot1337/solved-conjectures/issues/1620#issuecomment-7717186549),
and the [single-mark](finite-extension.md) and
[several-mark](several-marks.md) constructions. The
[order-four proof](order-four.md#strategy-and-credit) also records
the earlier
[complete-row argument](https://github.com/mk03133-netizen/grekos-typical-order/blob/17d1c7818838ac4a7ff45554522099d06ba88e7d/PAPER.md#forcing-a-complete-row)
of mk03133-netizen. We use the
[order-five method](order-five.md) of
[PR 3059](https://github.com/1337isnot1337/solved-conjectures/pull/3059),
especially its joint recovery of up to four descriptions from the
digits of a putative sum.

The
[order-six argument](https://github.com/1337isnot1337/solved-conjectures/blob/e5ea2b64b351aed47c678ef3456cb6ea2419730c/research/grekos-exact-order/order-six.md)
of [PR 3134](https://github.com/1337isnot1337/solved-conjectures/pull/3134)
supplies the three scales, coefficient intervals and tests on incomplete short
rows. We give these steps in full for general $`h`$. The two short rows in an
omission now have a joint bound on their endpoints. Small perturbations at
displaced endpoints keep the second system of tests finite before the upper digit
length is chosen.

## Stage conditions

A stage has a finite prefix through a cutoff $`T_0\ge1`$ containing $`0,1`$ and all
marks in a finite set $`\mathcal C`$. Marks exceed one. Above the cutoff take
precisely the integers whose residues lie in a prescribed set modulo a period. Call
these residues ordinary. They must include zero and give the entire residue group
in $`h`$ summands. Require protection of every mark and $`h`$-term coverage of
every nonnegative integer. Cancellation and padding with unmarked zeros then
determine all mark multiplicities from any sum of a fixed length at most $`m`$.

Start with $`\mathbb N_0`$ and no marks. Each stage adds one new mark and then
makes one gap at a chosen mark. Each operation preserves membership through the
preceding cutoff. After making a gap increase the cutoff into the periodic tail and
past the omitted integer.

## Adding a mark

We recall the [general marking step](order-four.md#adding-a-mark). Use $`d,T`$ for
the present period and cutoff. The letters $`B,M,L`$ in this section are local to
the marking step. By the
[cyclic lemma](https://github.com/1337isnot1337/solved-conjectures/blob/64537da6f4f1775cf15103f796d43510b8627a85/results/grekos-order-growth/cover.md)
at parameter $`h+1`$, take residues $`B`$ modulo $`M>8(h+1)`$ satisfying

```math
 0\in B,\qquad hB=\mathbb Z/M\mathbb Z,\qquad
 (mB-mB)\cap[2(h+1),6(h+1)]=\varnothing .
```

Choose $`d\mid X`$ with $`X>h(T+d)`$, and put $`L=4hm`$. For ordinary terms require
membership in the previous ordinary residues and allow at most two exceptions to
the digit condition

```math
 \left\lfloor x/(XM^j)\right\rfloor\bmod M\in B
 \qquad(0\le j\lt L).
```

Retain the old prefix. The new ordinary residues contain zero and have period
$`XM^L`$. Add as a mark the positive multiple $`a`$ of $`X`$ having no digits above
these places and digit

```math
 D_r=\left\lfloor4(h+1)/r\right\rfloor
 \qquad\text{at }4h(r-1)\le j\lt 4hr,\quad 1\le r\le m .
```

The new mark belongs to the old tail since $`a\ge X`$ and its old residue is zero.
Every ordinary term retained above the cutoff was in that tail too. Thus old
protections persist.

To solve a sum modulo $`X`$, choose $`h`$ old ordinary residues summing to the
target modulo $`d`$ and adjust one by a multiple of $`d`$. To go from $`V=XM^j`$ to
$`VM`$, take representatives below $`V`$. Subtract their sum from the target and
divide by $`V`$. Represent the quotient modulo $`M`$ by $`h`$ digits from $`B`$ and
add these times $`V`$ to the representatives. This proves full coverage of the new
period, using no exceptional digits.

Every representation below $`X`$ persists. For $`x\ge X`$ take the largest
$`1\le i\le L`$ satisfying $`2hXM^i\le x`$, if any. Lift the $`h`$ residues just
constructed modulo $`XM^i`$ into $`(T,T+XM^i]`$ and add the remaining nonnegative
multiple of $`XM^i`$ to one summand. For $`i\lt L`$ each term is at most
$`x\lt 2hXM^{i+1}\lt XM^{i+2}`$, leaving at most two exceptional digits. If there
is no such index, use the old period and lift into $`(T,T+d]`$ instead. This works
since $`h(T+d)\lt X\le x\lt2hXM\lt XM^2`$.

If $`r`$ copies of the new mark occur in an $`m`$-term sum equal to one avoiding
it, all remaining terms together spoil at most $`2(2m-r)\lt4h`$ places. At an
unspoiled place in band $`r`$, the difference of the lower remainders divided by
the place value is an integer of absolute value at most $`m`$. Thus a difference of
at most $`m`$ ordinary digits on each side equals $`rD_r`$ up to this carry modulo
$`M`$. Since $`4(h+1)-r\lt rD_r\le4(h+1)`$, that would put a member of $`mB-mB`$ in
the excluded interval, using zero for padding. The new cutoff is $`a`$.

## Preparing a gap

Now fix any stage and a chosen mark $`b\in\mathcal C`$. We keep the same marks and
prefix. The omitted integer will be $`N=N_P+KP`$, with $`N_P`$ a residue
representative in $`[0,P)`$. We must specify symbolic data for $`K`$ before
choosing $`P`$. We can then choose the numerical size of $`K`$ after $`P`$.

Each old or new term will have an interval of nominal coefficients. A profile
records these intervals for the ordered slots of a row. An interval sum denotes the
integer interval from the sum of the minima to the sum of the maxima.

### Symbolic parameters

Use $`C=100m`$ as the cap on endpoint coefficients, $`J_0=100m`$ and $`M=mC`$.
Write $`\mathcal C`$ for the set of marks. The parameters $`D,B,d`$ will be chosen
**after** the middle model. Define

```math
 H=B^d,\qquad \Delta=D\sum_{j=1}^{d} B^j,\qquad
 G=Q B H,\qquad L=J_0 G,\qquad K=mL-M\Delta .
```

Here $`Q`$ is a common multiple of all positive integers through $`(m+1)J_0`$. Take
$`D`$ sufficiently large depending on the middle model, then $`B`$ sufficiently
large relative to $`D,Q,h`$, then $`d=2^v`$ for a sufficiently large integer $`v`$.
In particular $`D H\le\Delta\lt 2D H`$ and $`100(m+1)C\Delta\lt G`$.

An endpoint is $`jG-\lambda\Delta+e`$ with integer fields satisfying $`0\le j\le J_0`$,
$`0\le\lambda\le C`$ and $`e\in\{-1,0,1\}`$. Admit only intervals in $`[0,L]`$ with
width at least $`10G`$ for nonmarks. Marks have just zero. Use the canonical
triples for zero and $`L`$. Every endpoint comparison needed in the low or middle
model is determined by the leading coefficient, then the signed coefficient of
$`\Delta`$, then the error. In comparing two sums of $`2m`$ endpoints, the combined
absolute error is at most $`4m`$ and the combined absolute coefficient of
$`\Delta`$ is at most $`4mC`$. These comparisons are consequently fixed before
$`D,B,d`$.

For a split of a total endpoint among $`r`$ places distribute the three integer
fields independently by floor and ceiling, fixing an ordering for the remainders.

* A nontrivial long boundary has leading coefficient in $`[J_0,mJ_0]`$, coefficient
  of $`-\Delta`$ in $`[0,M]`$, and error at most $`m`$ in absolute value. Split
  among $`m+1`$ slots and give the other ends all zero or all $`L`$.
* A nontrivial ordinary short boundary has leading coefficient in $`[J_0/2,pJ_0]`$,
  coefficient of $`-\Delta`$ in $`[0,pC]`$, and error at most $`m`$ in absolute
  value. Split among $`m`$ slots and give the other ends all zero or all $`L`$.
* Every supplementary short slot has interval $`[25G-C\Delta,(J_0-25)G-C\Delta]`$.
  The total interval contains $`[K-pL,pL]`$ with a margin exceeding $`L/2`$ at both
  ends. The same $`\lambda=C`$ occurs at both endpoints.

These choices meet the cap, width and error restrictions. Full profiles have every
interval $`[0,L]`$.

## Low groups

### The incomplete-row device

Use the [order-four construction](order-four.md#controlling-incomplete-rows), a
variant of the [Haight–Ruzsa method](https://arxiv.org/abs/1604.03015). Suppose
there are finitely many types $`a`$ with $`m`$ or $`h`$ ordered slots each, and a
finite list of integer constants. On a finite cyclic group $`U`$ whose prime
factors exceed any prescribed bound we can choose functions

```math
 f_{a,j}:U\to U,\qquad \sum_j f_{a,j}(z)=z.
```

If a signed sum of at most $`2m`$ outputs equals a listed constant, one of two
things happens.

* Occurrences of one sign include all slots of one type, possibly at different
  inputs.
* The signed counts balance at each type and position after forgetting inputs.

Here is a proof. Combine the coefficients for each type, input and position. Define
support size to be the number of type and input pairs with a nonzero coefficient
vector. For an equation failing both conclusions each such vector is nonconstant,
even modulo a prime exceeding $`8m`$. Indeed a nonzero constant vector would supply
a full type with one sign. Projecting the inputs and cancelling can introduce no
new slots of either sign, and does not change the signed counts by type and
position. Thus both failures persist.

Start with arbitrary functions summing to the input on a prime field. Suppose
support sizes below $`k`$ have been dealt with. For each old pattern of support
$`k`$ failing both conclusions, and each listed constant $`c`$, add a fresh prime
field and retain the old functions in the old coordinates. Above each old type and
input pair use a vector $`vZ+w`$ of new outputs for the new input coordinate $`Z`$,
with $`\sum v_j=1`$ and $`\sum w_j=0`$. For the pattern's nonzero coefficient
vectors $`r`$ require $`r\cdot v=0`$ and $`r\cdot w=0`$, except at one supported
pair where $`r\cdot w=c+1`$. This is possible since $`r`$ and the all-ones vector
are independent.

For a new equation of support at most $`k`$, projection to smaller support is
already excluded. If support stays $`k`$, projection is injective on the supported
pairs. Its own new field gives $`c+1`$ in place of $`c`$. Induct through $`2m`$ and
use the Chinese remainder theorem. We take all primes distinct, arbitrarily large
and coprime to any prescribed period.

### Two layers at one location

Let $`E`$ be the current finite prefix, including the marks and zero and one. Take
$`R>4m\max E`$, $`n=2b+R`$ and an initial prime above $`n+4m\max E`$. Extend the
prime group twice by fresh cyclic factors from the device, obtaining $`G_0`$ and
$`G_1`$. Keep all fixed elements of $`E`$ at their actual residues. Include among
the constants zero and all signed combinations of at most $`8m`$ terms from
$`E\cup\{n,R\}`$.

In an extension a type specifies a length, a profile and a target $`y`$ in the
preceding group. Include every admissible profile at both layers. A type's
preceding coordinates are fixed by position. They sum to $`y`$ for a long type and
$`y-b`$ for a short one. At layer zero use both lengths at every prime target, with
arbitrary such splittings. For a lift $`(y,z)`$ use the new device at input $`z`$
for a long type and $`z-b`$ for a short one. Denote the available outputs and fixed
terms by $`A_0`$ and put $`D_0=A_0\setminus\{b\}`$.

At layer one use all long types, and short types exactly for target $`y`$
satisfying $`n-y\in pD_0`$. Take the preceding coordinates from the chosen
layer-zero outputs giving $`y`$ or $`y-b`$ with the same length and profile. Use
the new device on lifts as before. Define $`A_1,D_1`$ in the same way. The
single-output test separates all outputs from fixed terms, and two coincident
outputs have identical type and position by the difference test. Projection
therefore takes $`D_1`$ into $`D_0`$ and only a mark itself can project to that
mark.

We use three properties of these groups.

1. In $`G_0`$ equal $`p`$-term sums have the same mark multiplicities. No sign has
   enough positions for a complete type. Balance lets us cancel corresponding
   output projections on the initial prime. What remains is an actual equality of
   fixed sums by the prime size. Use the prefix protection and zero padding. The
   assertion passes to $`G_1`$ by projection.
2. In $`G_1`$ an $`m`$-term equality at a mark with one side avoiding it forces
   that side to consist of a complete short type. No slot of that type occurs on
   the other side. Indeed an all-fixed collision is impossible. A common type and
   slot would allow cancellation in $`G_0`$, contradicting property 1. This
   excludes balance, and only the side avoiding the mark can fit a complete type.
3. In $`G_1`$ any $`2p`$ summands giving $`R`$ contain a full long type. Fixed
   terms alone cannot suffice. Positivity forces a full type. A short type of
   target $`y`$ would leave $`p-1`$ terms of projected sum $`e`$, so
   $`n-y=b+e\in pD_0`$, contradicting 1. A long type leaves $`m-3`$ terms of
   projected sum $`e`$, and its target satisfies $`n-y=2b+e\notin pD_0`$ by 1. Here
   $`m-3\ge0`$ since $`h\ge4`$.

### Preserving the prefix

Use $`r=100m^2`$ locations in succession. Denote the initial cutoff by $`B_0`$. At
step $`i`$ take the actual prefix through $`B_{i-1}`$ for $`E_i`$, and use the two
layers at this location with fresh $`R_i,n_i`$ and prime factors coprime to the
running period. Let $`d_i`$ be the product of that period and $`|G_{i,1}|`$. Keep
the current set through $`B_i>h(B_{i-1}+d_i)`$, and above $`B_i`$ also require
membership in the long outputs of full profile in $`G_{i,1}`$.

Coverage persists. For any target above $`B_i`$, solve independently in the two
periods and combine the $`h`$ summands coordinatewise. Lift into
$`(B_{i-1},B_{i-1}+d_i]`$ and add the remaining nonnegative multiple of $`d_i`$ to
one term. The lifted representatives already occur and the increased one satisfies
both restrictions. At lower targets the old representations persist. Mark
protection persists by inclusion. These temporary tails require only full
$`h`$-fold sums.

Put

```math
 q=\prod_{i=1}^{r}|G_{i,1}|,\qquad B'=B_r,\qquad Z=h(B'+q).
```

Keep all present terms through $`Z`$ as old singletons with their actual values. We
discard the temporary tail restrictions and retain the data of the groups. Write
$`n,R`$ for the simultaneous residues of $`n_i,R_i`$ modulo $`q`$, and choose the
representative $`n_0\in[0,q)`$ of $`n`$. Put

```math
 D_*=\{v\bmod q: v_i\in D_{i,1}\text{ except at most once}\}.
```

Each old singleton except $`b`$ belongs to $`D_*`$ modulo $`q`$. Exclude the
possible location with its value in $`(B_{i-1},B_i]`$, even if it happens to
satisfy the test there. Elsewhere it is fixed or an ordinary full-profile long
output. At such locations only a mark itself can have that mark's value. Give an
old unmarked term interval $`[0,L]`$ and a mark just $`[0,0]`$.

### Product rows and competing targets

At a low target $`x`$ modulo $`q`$, write

```math
 s=n-x,\qquad t=x-2b,\qquad s+t=R .
```

Supply a product long row of any profile for $`x`$, using that same profile at
every location. When $`s\in pD_*`$ supply product short rows for $`x-b`$. Use the
specified profile wherever $`s_i\in pD_{i,1}`$. Such a row is available by
projection. A witnessing tuple for $`s`$ leaves at most $`p`$ other locations. At
each of them use $`p`$ full-profile long outputs and solve freely in one remaining
position, using different positions at different locations. Each individual slot is
then in $`D_*`$. Exclude all $`p`$ possible exceptional locations of a short row
when using its structural labels.

A label specifies an old singleton or a product row and slot, including the length,
low target and profile. Always keep the chosen occurrence labels, even when
numerical values coincide. We will distinguish three kinds of long rows. Auxiliary
rows and regular rows with $`s\notin pD_*`$ use full profiles and need no tests.
Other regular long rows require versions satisfying tests. When using a long label
of this last kind exclude the at most $`p`$ locations lost to a witness of
$`s\in pD_*`$. Since long rows have no other structural defects, at most $`p`$
locations per occurrence suffice throughout. Even a comparison involving $`4m`$
labels or entries of witnessing tuples leaves at least $`100m^2-4mp>0`$ common
valid locations.

Call a short target competing if $`t\in pD_*`$ as well. Its opposite $`n+2b-x`$
exchanges $`s,t`$ and is competing too. We record some consequences of the low
labels.

* At a common valid location, property 2 forces the $`m`$ avoiding terms of any
  marked collision to be short and their product rows absent on the other side. It
  also applies when the marked side consists of $`b`$ and $`p`$ formal low labels
  for $`s`$. Indeed, if a product row appeared on both sides, its local
  type would appear on both sides as well. The avoiding side fills every
  position of that type. The other side would share a position, which
  property 2 excludes.
* Equal $`p`$-term sums give the same multiset of intervals. The signed counts of
  output types and positions balance in layer one, since neither sign can cover a
  type. Marks have the same multiplicities by property 1. Remaining fixed unmarked
  terms all have full interval, as do old unmarked terms represented by long
  outputs. Equal $`m`$-term sums with a mark on each side have a common mark to
  cancel by property 2. Thus one may also compare the aggregate intervals of the
  $`p`$ other terms when the specified marks differ.
* In the long type forced by property 3, actual labelled positions can only be old
  unmarked terms or long slots of full profile needing no tests. A tested long row
  would have a complement projecting into $`pD_{i,0}`$ at this location. These full
  positions will have all coefficients in $`[0,L]`$.

A direct low tuple for the target $`x`$ is a mark $`c`$ together with $`p`$ nominal
occurrence labels of sum $`x-b-c`$. At a competing target $`c`$ and the tuple
necessarily contain a copy of $`b`$. Compare with $`b`$ plus a witness for $`t`$ at
a common valid site. Otherwise the side containing $`c`$ would consist entirely of
short slots. Removing that copy of $`b`$ leaves a $`p`$-tuple of sum $`t`$ without
changing the aggregate interval. Pair with a low witness for $`s`$. At least
$`h-p=2`$ of the forced long slots lie in the tuple for $`t`$. Neither can be a
fixed mark, so both are unrestricted full positions from the original direct tuple,
even if $`c\ne b`$. Similarly any actual complementary tuple for $`s`$ has at least
two such slots. When two actual labelled tuples supply $`s,t`$ together, at most
$`m-3`$ of all their positions are outside a forced unrestricted full long type.

## Middle representatives

### Families and labels

Offer the following families before the middle verifier is defined.

1. Old singletons, auxiliary and regular long rows as before, with full profile for
   unconditional long rows.
2. Ordinary short rows, unrestricted at noncompeting targets and guarded at
   competing targets. Use one-sided profiles as above or a full profile. At a
   guarded row require any nonfull profile to record a direct low tuple for its own
   low target and use only the boundary derived from that tuple by the rule below.
   The tuple records low labels, profiles and positions, forgetting all pointers to
   further tuples. Use the list of possible labels even when they will have no
   versions. All structural conditions used for the full-position argument still
   apply to these labels. In particular auxiliary and unconditional long slots have
   full profile, and all other long slots require $`n-x\in pD_*`$.
3. Supplementary short rows, always at **noncompeting** targets and always with the
   indicated interior profile.

Call the guarded and supplementary slots and the marks **sparse**. Every other slot
and every old unmarked singleton will have all coefficients in its interval. The
sparse nonmarks will have grids starting at both endpoints, with additional lifts
described later. These classifications are fixed by the row data, independently of
any tests.

### Middle bounds

After fixing the low data take a sufficiently large integer $`u`$. Use

```math
 T=m\cdot10^{10}h^5,\quad U=T/m+100h,\quad
 F=2^{10hu},\quad J=2^u,\quad W=qF^J,\quad P=TW,
```

```math
 N_P=(T-1)W+n_0+q\sum_{j\lt J}(F/2)F^j.
```

In particular $`(T-1)W\le N_P\lt P`$ and $`N_P`$ projects to $`n`$ modulo $`q`$.
Write each middle representative as

```math
 v_0=z+aW+q\sum_{j\lt J}d_j F^j .
```

Old singletons use their actual values for $`z`$ with zero top $`a`$ and zero
digits. At each low target use auxiliary long rows with representatives
$`z\in(B',B'+q]`$, tops in $`[0,600h]`$ and zero nonfree displays. For regular long
and all short rows choose representatives in $`[0,q)`$ then adjust one by a
multiple of $`q`$ so that the sum is literally the least representative of $`x`$,
including $`b`$ on a short row. This adjustment is bounded in terms of the low
data. Use tops in $`[20,U]`$ with total at most $`T+301h`$ on regular long rows and
$`T-1`$ on short ones. Untested regular rows have zero nonfree displays.

### Versions and guards

Every short row records an ordered $`p`$-tuple of low labels avoiding $`b`$ with
sum $`s`$. These are old singletons or product slots, retaining profiles but
forgetting tops, versions and all choices of tuples by other rows. We may
distinguish auxiliary and regular long slots. For a guarded row with a nonfull
profile the recorded direct low tuple is separate from this tuple for $`s`$.

A row records the family, product data, ordered representatives, ordered tops and
required tuples. A class is one slot of a row before any versions, or an old
singleton. At each digit of a row select one free position. The other positions
have prescribed displays. The free digit takes the unrolled sum $`q_j`$ minus the
sum of those displays. The choices of $`q_j`$ in $`[0,F)`$ are independent from
digit to digit, subject to the guard restriction below and any pins of the version.
An auxiliary row uses selections independent of its tops.

A version has a binary identifier. Its assignment of pins fixes certain $`q_j`$ to
allowed values. A complete version means one occurrence of every position of the
same row with the same identifier. Untested rows have just one version, treating
all auxiliary top choices together for completion. The possible digits of a slot
form a product. Thus even when we mix the slots from independent inputs of the same
version, the sum at each digit observes the required interval and any pin.

The guard tables below can simultaneously make all occurrences of a list of at most
$`2m`$ nonfree at a digit above zero if the list contains no complete version. At
these digits the nonfree displays are $`D_m=\lfloor F/(1000h)\rfloor`$ for short
slots and zero otherwise. Say a table is fixed for a recorded tuple for $`s`$ if
its free selections avoid the indicated positions on every row matching each label,
for all sampled bit values. A singleton is always avoided. At every guard fixed for
the tuple require

```math
 F/2-p D_m-B_m\le q_j\le F/2+B_m,\qquad B_m=100h .
```

All nonfree displays, including the readings used later, are nonnegative and
smaller than $`F/(100h)`$. For sufficiently large $`u`$ the digit-zero corrections
have magnitude below $`F/100`$, and $`Z\lt W`$.

These choices give absolute slot digits less than $`2F`$, digit parts of absolute
value below $`4W`$ and every representative below $`(U+6)W`$. All regular terms
exceed $`B'`$ for large $`u`$. The signed middle carry stays within $`[-B_m,B_m]`$
by successive division by $`F`$, using at most $`2m`$ slot digits and a possible
target digit $`F/2`$. A complete short version has
$`0\le Y\le(T-1)W+(W-q)+(q-1)=P-1`$ by normalization, counting the mark $`b`$ in
$`Y`$. The inequalities

```math
 \begin{aligned}
 p(U+6)+1 &\lt T-1-300h,
 \\ h(600h+2)+p(U+6)&\lt T-1,
 \\ T+301h+2+p(U+6)&\lt 2T-1
 \end{aligned}
```

exclude wrap in the short and long candidate tests and exclude auxiliary completion
in an omission.

Indeed, a sum of $`p`$ representatives with two marks is below $`P`$. A complete
auxiliary row plus $`p`$ representatives is below $`N_P`$, since each auxiliary
term is below $`(600h+2)W`$. A regular long sum is below $`(T+301h+2)W`$ by
normalization, so adding $`p`$ representatives gives less than $`N_P+P`$.

### Middle tests

Write $`Y`$ for the middle sum of a complete version, including $`b`$ on a short
row. Let $`I`$ be the sum of its slot intervals. A candidate is an ordered
$`p`$-tuple of classes, with repetitions. Write $`I'`$ for its aggregate interval.
Require the following absences modulo $`P`$, allowing arbitrary admissible versions
and choices within the candidate classes.

* A tested long row excludes $`N_P-Y`$ against candidates avoiding $`b`$ with
  $`K\in I+I'`$.
* An ordinary short row excludes $`Y-b-c`$ at every mark $`c\in\mathcal C`$ against
  candidates with $`I\cap I'\ne\varnothing`$.
* A supplementary short row excludes $`Y-b-c`$ at every mark against all candidates
  with at least one nonsparse term, regardless of interval.

The size checks imply that a congruence in any such test is an integer equality.
The candidate lists use only fixed row data and symbolic endpoint comparisons. In
particular no acceptance decision is used to determine the lists.

We prove below that every admitted version gives the required absences for every
complete mixed sum, and that each allowed vector of digit sums satisfying the
absences against the set of all admitted versions has an admitted version. Keep all
old terms and all slots from all admitted versions as nominal middle occurrences.
An occurrence retains its labelled slot, identifier when applicable and numerical
value.

### Middle coverage calculations

Write the target as $`y=X+kP`$ with $`0\le X\lt P`$, and let $`x=X\bmod q`$. Call a
nominal tuple of $`p`$ representatives avoiding $`b`$ and summing to $`N_P-X`$
complementary at $`X`$. Its existence implies $`300hW\lt X\le N_P`$ by the size
bounds and $`s\in pD_*`$ by projection.

For the auxiliary range $`Z\le y\le300hW`$, subtract the sum of the auxiliary low
representatives, which is at most $`Z`$, and divide by $`q`$. The first $`J`$
base-$`F`$ digits give the unrolled sums, and the remaining quotient in
$`[0,300h]`$ can be distributed among the tops. Below $`Z`$ the old singletons
suffice by nonnegativity.

For $`X\ge300hW`$ on a regular long row take $`Y=X`$. For $`X\lt300hW`$ with
positive upper coefficient use $`Y=X+P`$ on a long row, reducing the upper
coefficient by one. Divide $`(Y-x)/q`$ in base $`F`$ as before. The top total is
between $`300h-1`$ and $`T+300h`$, within $`[20h,hU]`$. For a short row with a
complementary tuple take $`Y=X`$. Then $`x-b`$ is subtracted from $`X-b`$, giving
the same division. The short top total is between $`300h-1`$ and $`T-1`$, within
$`[20m,mU]`$. Use the low labels of an actual complementary tuple of sum $`N_P-X`$
avoiding $`b`$. At a guard fixed for this tuple its digits total between zero and
$`pD_m`$. Adding the tuple to $`X`$ gives $`N_P`$, so the ordinary digit $`q_j`$
lies in the required guard interval, by the carry bound. That interval lies
strictly inside $`[0,F)`$, leaving no other representative.

## Choosing a profile for coverage

Let $`0\le X\lt P`$ and $`0\le k\le mL`$. Define $`\mathcal S`$ as the nominal
middle $`p`$-tuples of sum $`N_P-X`$ avoiding $`b`$, and $`\mathcal D`$ as the
nominal tuples of sum $`X-b-c`$ over the marks $`c`$. These use all admitted middle
occurrences, before selecting any upper lifts. Write $`[a_s,b_s]`$ and
$`[a_t,b_t]`$ for their respective common intervals when nonempty. The low balance
argument applies independently of all upper choices.

First dispose of $`k=0`$ and $`X\lt300hW`$ by the old singletons or the
auxiliary construction above. In the remaining cases a small residue
$`X\lt300hW`$ has $`k\ge1`$, so that passing to $`Y=X+P`$ leaves a
nonnegative upper coefficient.

* If $`\mathcal S`$ is empty, take a full regular long row, with the usual
  small-residue option. Otherwise use a long row at any noncompeting target for
  $`k\lt K-pL`$, with interval $`[0,K-pL-1]`$. At a competing target use
  $`[0,K-b_s-1]`$ for $`k\lt K-b_s`$ and $`[K-a_s+1,hL]`$ for $`k>K-a_s`$. These
  one-sided profiles meet the splitting rules and pass the long test. Indeed the
  subtracted $`\lambda`$ total is at most $`pC\lt M`$.
* Now $`\mathcal S`$ is nonempty and $`k\ge K-pL`$. If $`\mathcal D`$ is empty,
  choose a full ordinary short profile. If $`k\lt a_t`$, choose $`[0,a_t-1]`$. If
  $`k>b_t`$, choose $`[\max(b_t+1,L/2),mL]`$. These rules also define the allowed
  profiles from direct low tuples on guarded rows. They obey the splitting
  inequalities since $`K-pL=L-M\Delta>L/2`$. The chosen ordinary interval misses
  every opposing interval for this middle target. The required middle version
  exists. At a competing target the upper coefficients must also respect
  $`[K-b_s,K-a_s]`$, as arranged below.
* Suppose $`\mathcal D`$ is nonempty and $`a_t\le k\le b_t`$. If **any** direct
  tuple contains a nonsparse slot, that slot supplies an interval of width at least
  $`10G`$. Every other slot has both endpoints and gaps at most $`H`$. Thus that
  tuple has every height between its endpoints, by successive interval addition.
  Indeed, translating an integer interval of width at least $`H`$ by values
  separated by at most $`H`$ leaves no gaps, and this can only increase the width.
  Append $`b,c`$. In particular this works at every competing target by the two
  full positions.
* The remaining target is noncompeting, $`K-pL\le k\le pL`$ and every nominal
  direct tuple is sparse. If any of these tuples actually supplies $`k`$, again
  append $`b,c`$. Otherwise take a supplementary short row at $`X`$. Its middle
  tests pass since no nonsparse direct tuple exists. Its high tests will pass since
  no actual sparse direct tuple supplies $`k`$. This last dichotomy is applied only
  after the set of all admitted lifts is defined.

In these instructions offer the indicated short profiles in advance for all
permitted low data. A guarded row may use the full profile without any record of a
direct tuple. For a nonfull profile require a low tuple and one of the stated
formulas, using its actual interval endpoints and retaining only admissible splits.
The choice to use a particular row for coverage takes place after admission of all
versions.

## Paired endpoints

For every sparse nonmark occurrence with nominal interval $`[l_i,u_i]`$ include the
full grids $`l_i+jH`$ and $`u_i-jH`$ inside that interval, $`j\ge0`$. This applies
even if the occurrence has no further upper lifts. It supplies the endpoints and
bounds successive gaps by $`H`$.

For a guarded ordinary row let $`A=\sum l_i`$ and $`Z_1=\sum u_i`$. Write
$`\lambda(E)`$ for the coefficient of $`-\Delta`$ in any recorded endpoint $`E`$.
Put

```math
 \Lambda=\lambda(A)+\lambda(Z_1).
```

Only one of the two terms can be nonzero. If positive, $`\Lambda`$ is inherited
from one aggregate endpoint of the recorded low direct tuple. If the maximum with
$`L/2`$ was selected instead, the contribution is zero.

**Joint bound.** For two guarded rows with opposite targets,

```math
 \Lambda_1+\Lambda_2\le (m-3)C .
```

If both contributions are positive, take the two recorded tuples and remove the two
compulsory copies of $`b`$ as above. They become a pair of $`p`$-tuples for
$`s,t`$. Together they have at most $`m-3`$ positions outside a full long type, and
the full positions have $`\lambda=0`$. If only one contribution is positive, use
any low witness for the opposite side to reach the same bound. Only a single common
valid location is needed. The same proof, with one actual complementary tuple in
place of the opposite direct tuple, gives

```math
 \Lambda+\lambda(a_s)\le (m-3)C,\qquad
 \Lambda+\lambda(b_s)\le (m-3)C .
```

When $`\Lambda=0`$ in these last inequalities one can use any low witness
for $`t`$ opposite the complementary tuple. At $`h=4`$ we have $`2p=h`$, so
the forced long type fills every position of the pair. At a competing target a
direct tuple then has $`c=b`$, since otherwise the fixed mark $`c`$ would
remain after removal of $`b`$. Both full slots have endpoint weight zero.

Here and below the bookkeeping of low witnesses concerns at most $`4m`$ occurrences
in any comparison, within the stated allowance of sites.

## Guarded lifts at clipped endpoints

Fix exact middle values, one from every position of one admitted guarded version
with sum $`X-b`$, and an actual nominal complementary tuple for $`N_P-X`$. These
finite data are fixed before $`D,B,d`$. We require all heights in

```math
 [E_-,E_+]=[A,Z_1]\cap[K-b_s,K-a_s].
```

Ignore empty intersections. For every completed upper row for these fixed data the
sum must remain inside the intersection, even under mixing. Then the opposite
height is available from the fixed complementary tuple by its two full positions
and the endpoint grids on all other occurrences.

The intersection has width at least $`4mH`$. Indeed the nominal width is at least
$`10mG`$, and the complementary width is at least $`2L`$. A crossed difference
between a nominal endpoint and a clipped boundary is at least $`G/2`$ in absolute
value if the leading coefficients differ. When they agree the clipped boundary has
larger $`\lambda`$ by at least $`3C`$ by the joint bound. It is therefore smaller
by at least $`3C\Delta-2m`$. These estimates also give the stronger lower bound
$`\min(10mG,2L,G/2,3C\Delta-2m)`$ on the intersection width.

For each endpoint $`E`$ use a separate upper row of $`m`$ positions. At an
unchanged lower or upper endpoint take $`z_i=l_i`$ or $`z_i=u_i`$ respectively. At
a displaced endpoint construct

```math
 z_i=J_iG-\alpha_i\Delta+e_i,\qquad
 \sum_i z_i=E,\qquad l_i+2H\le z_i\le u_i-2H .
```

We require $`QJ_i`$ and $`D\alpha_i`$ integral and $`|\alpha_i|\le C+2`$. The
errors $`e_i`$ split the constant error of $`E`$, so $`|e_i|\le1`$. First choose
preliminary coefficients $`\alpha_i^0`$ with denominators dividing $`m`$. Denote
the leading coefficients of $`l_i,u_i`$ by $`f_i,g_i`$ and those of $`A,Z_1,E`$ by
$`f,g,j`$ respectively.

* At a displaced endpoint necessarily $`f\lt j\le g`$. Equality $`j=f`$ would put
  it below $`A`$ by the joint bound. When $`j\lt g`$ take
  $`J_i=f_i+(g_i-f_i)(j-f)/(g-f)`$ and $`\alpha_i^0=\lambda(E)/m`$. The leading
  positions are strictly interior with denominators dividing $`Q`$. Thus the margin
  at this scale is at least $`G/Q=B H`$, enough for all finer corrections with
  $`B`$ sufficiently large.
* When $`j=g`$ take $`J_i=g_i`$ and
  $`\alpha_i^0=\lambda(u_i)+(\lambda(E)-\lambda(Z_1))/m`$. The added amount is at
  least $`3C/m`$, while $`\alpha_i^0\le C+1`$ by the balanced split of the upper
  endpoints. This keeps every position below its upper endpoint with room for the
  later perturbations. Indeed $`\lambda(u_i)`$ differs from $`\lambda(Z_1)/m`$ by
  less than one, so $`\alpha_i^0`$ differs from $`\lambda(E)/m`$ by less than one.
  The lower endpoint is at least $`10G`$ below the upper one.

Give the displaced upper rows distinct perturbations. Their number is bounded by
twice the finite number of middle tuples with witnesses and is fixed before
$`D,B,d`$. Assign successive distinct powers of $`4m+1`$ to the first $`m-1`$
positions of each such row, with different powers across all rows. Assign to its
last position the negative sum of the first $`m-1`$ powers. Call these integers
$`r_i`$. A sum of at most $`2m`$ such integers with repetition can vanish only if
in each row all positions have equal multiplicities. Indeed, after subtracting the
multiplicity of the last position the coefficients of distinct powers have absolute
value at most $`2m`$, so they must vanish successively modulo $`4m+1`$.

Put $`R_0=1000h`$. Choose $`D`$ a multiple of $`mR_0`$ greater than
$`100m^2 R_0(1+\max |r_i|)`$, taking maximum zero when there are no such rows. Set
$`\alpha_i=\alpha_i^0+R_0 r_i/D`$. This leaves all row sums unchanged, the
perturbation in any sum of $`2m`$ signed coefficients has absolute value less than
$`1/(2m)`$, and the preceding margins hold. For specificity take any radix
$`B>10^6 Q h^3(C+2)D`$. These choices do not affect the earlier symbolic decisions.

### Heights supplied by these two rows

Write $`w=E_+-E_-`$ and $`T_0=\lfloor w/(2H)\rfloor`$. For the lower row choose
nonnegative capacities $`t_i`$ summing to $`T_0`$ with $`z_i+t_iH+H-1\le u_i`$.
Each position has room for the last $`H-1`$ and the total room is at least $`w`$.
Reserving that last part and rounding down costs less than $`2mH`$ altogether. The
stronger width bound above gives $`w\ge4mH`$, so the distribution is possible. For
the upper row choose capacities in the reverse direction,
$`z_i-t_iH-(H-1)\ge l_i`$.

At each of the $`d`$ digit positions select exactly one slot of this row. For the
lower row supply

```math
 z_i+tH+\sum_{j\lt d:\ i\text{ selected}} a_jB^j,
 \qquad 0\le t\le t_i,\quad 0\le a_j\lt B .
```

For the upper row subtract the two displacements instead. These choices are
independent in each slot. The total displacement in either case ranges over the
entire interval $`[0,(T_0+1)H-1]`$. It is at most $`w`$, and twice its maximum is
at least $`w-1`$. Thus the two rows cover the intersection. Every complete sum from
either row is valid.

The selections for these rows will be independent of any identifiers. A guarded
upper row fixes the entire labelled tuple of numerical middle occurrences, the
complementary witness and the endpoint direction. A class fixes also a position and
a top $`t`$. **Completion** of the guarded upper row means using all its positions
with arbitrary permitted tops. The independent top choices guarantee the clipped
range for every such completion. An endpoint grid occurrence is a separate class
per fixed grid step. There are boundedly many such classes before $`d`$. Indeed
$`L/H=J_0 Q B`$ is constant at this point. Any needed comparison for the capacities
or grid steps has the form $`aH-c\sum_{j=1}^{d-1}B^j+e`$ against zero, with
$`a,c,e`$ fixed integers, $`|c|\lt B/10`$ and bounded $`e`$. A nonzero $`a`$
decides, then a nonzero $`c`$, then $`e`$ for all sufficiently large $`d`$. In
particular $`T_0`$ is fixed by comparing $`w`$ with the finitely many possible
multiples $`2tH`$. Fix the capacities by taking the lexicographically least
admissible vector. The classes are therefore fixed for all sufficiently large
$`d`$.

In radix $`B`$ write the leading part of $`z_i`$ as $`(QBJ_i-D\alpha_i)H`$. The
remaining digits are $`-D\alpha_i`$ at $`1,\dots,d-1`$ and $`e_i`$ at zero. Grid
endpoints have the same formula with their original fields. For any unselected
digit above zero the signed contribution is thus fixed, including at every grid
digit. At selected digits add or subtract an independent number from $`[0,B-1]`$.

## Supplementary lifts and their tests

Use all choices of one numerical middle representative from each position of any
admitted supplementary version with sum $`X-b`$. A supplementary upper row fixes
the entire ordered tuple of these labelled middle occurrences and the entire
ordered vector of permitted upper tops. A class specifies one position of this row.
A complete supplementary upper version uses all its positions with the same upper
identifier. Include all such classes when forming the test lists, even if a row
eventually gets no admitted identifiers. Each high coefficient has the form

```math
 t_i H+\sum_{j\lt d}d_{ij} B^j,\qquad
 l_i+4H\le t_iH\le u_i-4H .
```

Here all $`l_i,u_i`$ are the supplementary endpoints. The coefficient sets are in
addition to the grids. Use ordinary unrolled sums $`0\le q_j\lt B`$, one free slot
per digit, with the other displays specified below and with the usual pinning
within a version. Every display has absolute value at most $`(C+2)D`$. The free
digit is $`q_j`$ minus the other displays. The whole digit part has absolute value
below $`3H`$, so these coefficients remain in the prescribed intervals.

For $`K-pL\le k\le pL`$ take ordinary low digits of $`k`$ and distribute
$`\lfloor k/H\rfloor`$ among the tops. The aggregate endpoint margin exceeds
$`L/2`$, which pays for the $`4H`$ margins and rounding in all $`m`$ slots. Thus
such top choices exist. Their list is fixed for large $`d`$ by the preceding
comparison argument.

At this high row test the absence of its total upper coefficient from **every**
$`p`$-tuple of sparse coefficient classes whose middle representatives sum to
$`X-b-c`$ at any $`c\in\mathcal C`$. These include marks at zero, endpoint grids,
guarded rows with fixed tops, and supplementary slots with fixed tops but arbitrary
admitted high identifiers. An individual occurrence remembers its exact numerical
middle representative. Use repetitions freely.

At every high guard the nonfree display of a supplementary slot is $`-DC`$. The
nonfree values of guarded slots and grids were fixed above. Keep the nonfree values
of guarded slots and grids at resets and readings too. A supplementary slot has
nonfree display zero at resets and $`1000h`$ times a monomial of its **bits** at
readings. In particular a high reading uses only binary symbols. The guarded rows
have no identifiers and ignore sampled values. Grids and marks are singletons for
the digit tests.

These rules use only fixed class lists before the high schedule is installed. Every
sparse slot is a product of digit intervals for fixed class and version, including
a singleton at each nonselected digit. Apply the verifier below. It gives an
admitted version supplying any desired vector of unrolled sums for which no actual
sparse opposing tuple exists. Conversely each complete version still certifies the
absence when its slots are mixed. This proves precisely the missing-height case of
coverage.

## Certificates for the two scales

We now construct the versions and the digit schedules used above. The same proof
applies separately at the two scales. At the middle stage the length parameter is
$`w=u`$ and the radix is $`F`$. At the upper stage $`w=v`$ and the radix is $`B`$.
Write $`R_*`$ for the radix and $`n_*=2^w`$ for the number of digit positions. In
either application all rows, classes and lists of ordered candidates to exclude
have bounded size independently of $`w`$. A witness to failure of one candidate
will use polynomially many bits in $`w`$. The exponent can depend on the fixed
$`h`$.

### Identifiers and digit schedules

An identifier gives a partial assignment of unrolled digit sums and one proposed
refutation per listed candidate. Its word records the individual bits of the
identifier at known positions and has a binary header specifying the class. The
remaining bits include an accepting computation history of the validator, described
below. Only the header changes from one slot to another in the same version. Old
singletons, untested rows, grids and guarded **upper** rows have no identifiers.
Selections for these rows ignore sampled values at the current scale.
Different guarded upper rows still distinguish the fixed middle
occurrences, including their middle identifiers. Keep all auxiliary tops together
in a middle selection and all tops of one guarded endpoint row together in an upper
selection. The selections for regular and supplementary versioned rows can depend
on their respective full ordered vectors of tops.

At the middle use blocks of $`hm`$ reset digits followed by one special digit. At
the upper stage use $`m`$ reset digits followed by one special digit. Start at
position zero, truncate at the prescribed length, and use these rules.

* At resets cycle the selected slot by the length of each row, independently of
  identifiers. Versioned nonfree digits are zero. In each full block there is a
  reset with all $`p`$ candidate terms nonfree. Indeed each row length exceeds
  $`p`$, so there is a slot of that length avoided by all its occurrences. At the
  middle, coprimality of $`m,h`$ allows the two choices simultaneously. The upper
  candidates use only length $`m`$ and singletons. Thus the intervals before,
  between and after the simultaneous resets have bounded length.

* At special digits provide a guard for every sample of at most $`\binom{2m}{2}`$
  identifier bits and every table choosing a position by row and sampled value. For
  a list of at most $`2m`$ occurrences sample one distinguishing bit per pair of
  different identifiers within a common row. The distinct sampled values in each
  row now separate its versions. If none is complete, choose a missing position for
  every sampled value. Unversioned rows use an absent slot independent of the
  sample. Singletons are always nonfree. This proves the stated guard property. At
  the middle one may prescribe constant choices on disjoint product rows to avoid
  the labels of a coarse tuple for $`s`$. Whether a guard is fixed for this tuple
  is tested on all relevant rows and sampled values, independently of acceptance.
* For each ordered candidate of $`p`$ classes use a fixed selection making every
  occurrence nonfree, choosing the least missing position per row. If $`k`$
  occurrences are versioned, reserve a reading digit for each monomial of degrees
  one through $`k`$ in the bit positions of a word, including repeated indices.
  Every nonfree versioned occurrence displays $`1000h`$ times this monomial
  evaluated in its own word. Unversioned occurrences retain their known digits when
  nonfree. An old term or a mark always has zero digits in its respective scale.
  Every remaining special digit can use any fixed guard.

A prescribed display is never changed by a pin. The free slot of a versioned row
takes the allowed unrolled interval minus the other displays, imposing any pin at
that digit. On an unversioned middle row only the selected digit varies,
independently over $`[0,F)`$. A guarded upper row uses the signed interval obtained
by adding or subtracting a digit in $`[0,B)`$ when selected, and the prescribed
signed offset otherwise. These rules apply at all digits, including resets that are
internal to an interval for a different candidate.

### Carry tests

For a middle row being tested write $`z,a`$ for the total of the low
representatives and the tops of its slots, excluding the added $`b`$ on a short
row. Use $`z',a'`$ for the candidate totals. In a long test set

```math
 a_*=T-1-a-a',\qquad
 e_j=F/2-q_j+\mathbf1_{j=0}(n_0-z-z')/q .
```

In a short test at $`c`$ use

```math
 a_*=a-a',\qquad
 e_j=q_j+\mathbf1_{j=0}(z-c-z')/q .
```

A nonintegral correction refutes the candidate immediately. Otherwise division by
$`q`$ reduces the equation to one modulo $`TF^J`$. At the upper stage use
$`e_j=q_j`$ and $`a_*`$ equal to the row top sum minus the candidate top sum, using
the signed top of every summand. In a guarded or grid class this top is
$`QBJ_i-D\alpha_i\pm t`$, with the sign of its displacement and the original
endpoint fields on a grid. It already includes the term with index $`d`$ in
$`\Delta`$. In a supplementary upper version the top is $`t_i`$, and a mark has top
zero.

For candidate digits $`d_{ij}`$ the required equality holds exactly when there is a
carry path

```math
 c_0=0,\qquad c_j+\sum_i d_{ij}-e_j=R_*c_{j+1},
```

with $`c_{n_*}\equiv a_*\pmod T`$ in the middle or $`c_{n_*}=a_*`$ upstairs. This
follows by successive division in the forward direction and telescoping in the
reverse direction. Every carry has absolute value at most $`100h`$. In the middle
use the earlier digit bounds. Upstairs the free digit has magnitude at most
$`B-1+(m-1)(C+2)D\lt2B`$, and the same $`2B`$ bound works for every signed digit.

Split at the simultaneous nonfree resets of this particular candidate. Subtract the
known sum of the unversioned digits there from $`e_j`$. Its residue modulo the
radix fixes at most one bounded incoming carry and hence the outgoing carry too.
Failure of either bound or of the congruence gives a local refutation. Between
resets, for given words, propagate the possible bounded carries using the integer
intervals of candidate digits at each position. Include both outer intervals and
require the boundary conditions simultaneously on empty intervals. This calculation
is exact since the sums of integer intervals are intervals, the digit sets are
products and the prescribed carries let all successful paths concatenate.

### Recovering candidate words jointly

At a reading let $`d'`$ be the known total of unversioned digits. The sum $`S`$ of
the indicated monomial over the $`k`$ versioned words must satisfy

```math
 |1000h S+d'-e_j-R_*c_{j+1}|\le100h,\qquad
 0\le1000h S\le1000hp\lt R_*/10 .
```

There is at most one possible value, by the spacing and the radix. A reading with
no value refutes the candidate.

For any chosen list of bit positions take all the monomial readings through degree
$`k`$ on this list. They determine the multiset of the $`k`$ restricted words. The
following binary argument gives a direct reconstruction. Start with $`k`$ empty
prefixes. Given the multiset of prefixes so far, fix any distinct prefix. For each
other distinct prefix choose one bit differing from the fixed one. The product of
the corresponding factors $`x_i`$ or $`1-x_i`$, each chosen to be one on the fixed
prefix, is its indicator among the current prefixes. There are at most $`k-1`$
factors. Multiply by the next bit. Summing this product over all the words gives
exactly the number of ones in the fixed prefix class at the new bit. Expanding the
product uses readings of degrees at most $`k`$. Split every prefix by these counts
and continue.

Reject inadmissible counts, wrong class headers or any reading that disagrees with
the reconstructed words. Include the headers in the **same** restriction as the
other bits and check their multiset, including repetitions. For $`k=0`$ use the
known classes directly. Since $`k\le p`$ is bounded, reconstruction and checking
all readings take polynomial time in the number of chosen positions. The joint
readings here serve the same purpose as the power sums in the
[order-five construction](order-five.md#joint-recovery-of-the-words).

### Local refutations

A proposed refutation can exhibit an impossible reading or decoding, a header
mismatch, a failed local condition in a word, a failed reset or an impossible
interval carry test. For a word or interval test use one joint restriction
including every bit needed by that check. Try all assignments of the decoded words
to the occurrences compatible with the headers, at most $`p!`$. Require failure for
every matching.

For a local word test specify an address and condition. Include the
required bits of **every** recovered word and use each word's own header
to determine the applicable condition. For each matching, at least one
word must fail. Testing just one occurrence would allow two equal headers
to hide a defective history by interchanging the words. For an interval
test keep one matching throughout the interval.

At an internal digit use the actual selections and displays. To obtain the other
displays of a free occurrence's version, change only its header to the
corresponding slot. A refutation may supply candidate pin indices separately for
each matching. Verify by the included bit fields that any pin used is active at the
specified digit. In the absence of an applicable verified pin allow the full
unpinned interval. This can only enlarge what an actual candidate could use. A
refutation must verify all preconditions for its check. Missing bits or digit sums
cannot supply evidence of failure.

The checks are sound for every completion of the queried unrolled sums. A genuine
candidate gives all readings and local word conditions, and its true assignment to
the occurrences is among those tried. Its actual carry path survives the possible
enlargements of the free digit intervals.

For completeness suppose no local refutation exists. Successful decodings on
overlapping lists agree as multisets on their intersection by uniqueness. Starting
from the full header, adjoin a pivot bit whenever this increases the number of
distinct restrictions. There are at most $`k-1`$ such increases for $`k\ge1`$. Once
no more are possible, each individual bit is determined on each pivot class,
including classes of repeated words. Thus there are $`k`$ whole words. Adjoining
any one check's positions to the pivots gives exactly the restrictions of these
words, since every individual bit is already determined. This use of the pivots
requires only the bounded queries estimated below.

Apply this conclusion to each local word check. All words are genuine. For each
interval include the applicable pin fields for every possible matching.
Permutations of words with equal headers leave the sum of the digit sets unchanged.
We can therefore fix the same matching for all intervals.
Thus an impossible interval would fail for every matching. The reset and interval
checks now give a single global carry path for the reconstructed whole words. This
produces an actual candidate. Consequently every absent candidate has a bounded
refutation.

### Verification and the order of choices

The validator is a deterministic program. It checks the identifier format, active
flags, distinct active addresses, permitted values at all assigned places, zero
padding and one valid refutation for every listed candidate. In particular every
digit sum mentioned by any test, including its monomial readings and boundary
resets, must occur in the assignments. Both the ordinary digit interval and the
extra middle guard restriction are computable at a given address. For unversioned
upper rows all offsets, selections and digit ranges at that address are known.

Include in the word the identifier bits at fixed positions and a rectangular binary
encoding of an accepting computation with a time bound $`\tau`$ and padded halting
behavior. Use a deterministic universal machine whose initial tape includes the
verification program, the common finite data and sizes, the row and the proposed
identifier. In addition to the separate class header, encode the row on this tape
without the slot number. Require the prescribed initial configuration, agreement of
row and header and agreement of copied identifier bits. Check each update using the
preceding three nearby cells, with a fixed finite alphabet recording the head and
state, and enforce the boundary, accepting cells and padding. These are separate
local conditions on boundedly many bits. The whole collection holds exactly for a
valid word with its genuine history. For example, give the machine
both the executable program and a readable copy. Compare both fields
in a decoded initial configuration with the readable copy. An input of
length $`\ell`$ fits in a history of width $`\ell+2\tau+O(1)`$, using
implicit blank padding. On acceptance the machine can first return
its head to the initial position and then stay put.

When checking a decoded word, compare only common data, program and sizes with the
checking machine's own input. The decoded row and identifier must match that word's
own header and fields. An update check uses the indicated cells directly. It never
runs the machine on a decoded input.

The following budgets can be used at each scale.

* A pin field needs $`O(w)`$ bits, since the address uses $`w`$ bits and a middle
  digit uses $`10hu`$ bits, while the upper radix is fixed before $`v`$. Each
  header has bounded size. At any of boundedly many internal digits an occurrence
  needs a bounded sample, at most $`m`$ other displays of bounded degree, and at
  most $`p!`$ supplied pin fields. A common list of $`w^2`$ bit positions suffices
  for any one check for large $`w`$, including the header, pivots and any local
  word conditions needed in that check.

* There are $`O(w^{2p})`$ queried digit sums per refutation by counting monomials
  on the bit list and adding the bounded number of interval and boundary digits.
  The number of candidates is fixed. Allow $`w^{2p+2}`$ pins and pad identifiers to
  $`w^{2p+5}`$ bits. A refutation describes the bit positions, local check or
  interval, orderings and applicable pin indices. The monomial addresses are
  computed from the positions. Positions in a history of size polynomial in
  $`\tau,w`$ use $`O(\log\tau+\log w)`$ bits and fit in $`w`$ bits for any eventual
  fixed polynomial choice of $`\tau`$ and sufficiently large $`w`$.

The validator takes time polynomial in $`w,\log\tau`$ with exponent independent of
the eventual polynomial chosen for $`\tau`$. It does arithmetic on indices and
checks only specified bits of words. Samples have bounded size and table sizes are
fixed because the row lists and $`h`$ are fixed. They can be indexed by the sample
positions and an index in a fixed finite table list. Monomial addresses can
likewise be computed directly by enumerating degrees and indexing ordered tuples of
word positions, allowing redundant readings. The reconstruction, carry tests and
searches of the supplied polynomial pin list take polynomial time. There is no scan
of an entire history or of the $`2^w`$ digits.

In particular the upper validator never forms $`H`$ or $`\Delta`$. For a guarded or
grid class store its stabilized integer top, including the prescribed multiple of
$`H`$ in top units, and its two signed offsets at zero and above zero. These are
constants before $`v`$. The only further change in such a digit is the indicated
signed interval at a selected slot. The supplementary tops, exact middle values and
lists of matching middle sums are also fixed before $`v`$.

Choose $`\tau=w^a`$ for a sufficiently large fixed integer $`a`$ and then $`w`$
sufficiently large. The history length, sample and reading counts and total length
including reset spacing are polynomial in $`w`$. They fit the available $`2^w`$
digit positions.

Take all accepted identifiers with their actual words. The guard and reading
schedules were fixed before acceptance. Given an allowed vector satisfying the
absences against the resulting sets, choose a refutation of each listed candidate
and pin the union of all queried places to the vector's values. The budgets give an
admitted identifier. Conversely all mixtures in any one complete version preserve
the pins and hence their refutations.

First apply this proof to the middle model with its fixed symbolic data. After its
construction choose the upper arithmetic and the stabilized upper class lists.
Apply the proof again to the sparse coefficient classes with fixed numerical middle
representatives. In particular all supplementary high rows are offered before
deciding whether any particular height needs one. This justifies the coverage
dichotomy against the final set of lifts.

## Protection and omission

Each finite lift is a nonnegative integer $`v_0+kP`$ of its specified middle
representative $`v_0`$, with $`0\le k\le L`$. Only actual marks have marked low
residues at common valid sites. For each occurrence in an equality choose one of
its full descriptions and keep it throughout. An upper description fixes the
numerical middle occurrence with its own row and version. This determines the low
label as well. A grid occurrence has no upper version and is always nonselected.
Coincidences of numerical values do not require any identifications of their
descriptions.

**Mark protection.** At a collision with a mark $`c`$ the $`m`$ avoiding terms must
be short, and their product rows are absent from the other side. Unless the
avoiding side is a complete middle version the middle nonfree guard gives $`m`$
short displays against at most $`p`$, impossible with the carry bound. For a
complete version, add $`b`$ to both middle sums modulo $`P`$. The result is
$`Y\equiv b+c+\sum v'_i\pmod P`$, with $`v'_i`$ the $`p`$ opposite middle
representatives. This is an integer equality because both sides lie in $`[0,P)`$.
The two coefficient sums therefore coincide as well. This contradicts the middle
test for an ordinary row. On a supplementary version only entirely sparse opponents
are left.

If the $`m`$ avoiding occurrences form a complete supplementary **upper** version,
its upper test rules out the equality. Otherwise there is no complete upper row
across the two sides. Indeed the $`p`$ opponents do not fit a complete row, and the
low collision rule excludes shared rows. The singleton grid choices count as
nonselected. In the equality of upper coefficients start with carry
$`c_0=0`$. If $`s_j`$ is the digit sum of the avoiding side minus that
of the marked side, then $`c_{j+1}=(c_j+s_j)/B`$ is integral. Since
$`|s_j|\lt4mB`$, the carry stays within $`[-100h,100h]`$.
Choose a simultaneous nonfree upper guard above zero. Every avoiding
digit, even from a grid, equals $`-DC`$. Each opposite digit has absolute value at
most $`(C+2)D`$. The discrepancy has magnitude between $`(C-2p)D`$ and
$`2m(C+2)D`$, impossible modulo $`B`$ with carry bounded by $`100h`$. This proves
protection.

**Omission.** Let $`N=N_P+KP`$. If $`2m`$ terms avoiding $`b`$ sum to $`N`$, the
middle projection first forces a complete version. Otherwise at a simultaneous
nonfree guard their displays total at most $`2mD_m`$ against $`F/2`$. Auxiliary
completion is impossible by size. A complete regular long row and its $`p`$
opponents would have total middle sum exactly $`N_P`$ by the no-wrap estimate. The
opponents project to $`pD_*`$, so this long row requires a test. Since the
coefficient sums would total $`K`$, the test excludes the opposing tuple.

Take a complete short version. The other $`m`$ terms give $`b+s`$ modulo the low
product. The low marked-collision rule against $`b`$ and the $`p`$ recorded low
labels forces all of them to be short, on product rows disjoint from the recorded
labels. Unless those $`m`$ are a complete version a single middle guard can be
fixed for the labels and nonfree for those $`m`$ terms. Choose a missing slot on
every product row of the $`p`$ labels, independently of identifiers, and
distinguish identifiers on the disjoint rows by sampled bits. The middle
discrepancy from $`F/2`$ including the incoming carry is now in
$`[D_m-2B_m,mD_m+2B_m]`$, strictly inside $`(0,F)`$ for sufficiently large $`u`$.
The two complete short versions have low targets satisfying $`(x_1-b)+(x_2-b)=n`$
modulo $`q`$. Hence $`n-x_1=x_2-2b`$ and conversely. Both targets are competing, so
all $`2m`$ slots are guarded ordinary ones.

A complete guarded upper row, with coefficient sum $`k`$, has exact middle sum
$`X-b`$. Its fixed complementary tuple can supply $`K-k`$, since this lies in the
required interval and two of its positions have the entire range $`[0,L]`$. The
remaining $`m`$ terms of the omission therefore equal $`b`$ plus those $`p`$ lifted
terms, contrary to mark protection at $`b`$.

Otherwise choose a simultaneous nonfree upper guard. Here group all tops of a
single guarded endpoint row together, since any use of all its positions would be a
completion just excluded. The required digit of $`K`$ is $`-DM`$. The initial carry
$`(\sum v_0-N_P)/P`$ has magnitude below $`2m`$. All signed digits before the
chosen guard have magnitude less than $`2B`$, so the absolute carry stays at most
$`100h`$ by

```math
 (100h+4mB+DM)/B\lt100h .
```

At this nonfree guard the discrepancy before adding the carry has magnitude at most
$`D(2m(C+2)+M)\lt B/2`$.

For a grid or unchanged endpoint set $`r_i=0`$ and use the corresponding nominal
weight $`\lambda`$ for $`\alpha_i^0`$. The discrepancy at this guard is

```math
 D\left(M-\sum_i\alpha_i^0\right)-R_0\sum_i r_i .
```

* If any displaced endpoint rows occur, the sum of their perturbation integers
  cannot vanish since this would complete an upper row. Both terms are multiples of
  $`R_0`$, since $`mR_0\mid D`$. The first is either zero or has magnitude at least
  $`D/m`$. The second has magnitude less than $`D/(2m)`$. The discrepancy therefore
  has magnitude at least $`R_0>100h`$, so the carry cannot cancel it.
* Otherwise every contribution comes from one of the two nominal endpoints of its
  slot. In each complete middle version the contributing $`\lambda`$ values sum to
  at most $`\Lambda`$, since the profile is one-sided or full. The joint bound
  leaves a discrepancy of at least $`3CD`$.

Both cases are impossible. This proves the omission.

## Tail and limit

We have finite coverage through $`(mL+1)P-1`$. For the next coefficient $`k=mL+1`$
also cover $`0\le X\le P/(3m)`$. Indeed $`N_P-X>p(U+6)W`$, so a full long row
works, with coefficient $`k`$ or $`k-1`$ in $`[0,hL]`$.

Every finite lift is below $`(L+1)P`$. The sum of $`m`$ short terms is below

```math
 mLP+m(U+6)W=(mL+1)P+m(100h+6)W .
```

Start the tail at $`T_*=(mL+1)P+1000mhW`$ with the ordinary full-profile product
long residues and zero modulo $`q`$. Since $`N\lt(mL+1)P\lt T_*`$, no tail term can
affect the omission. At every low location a tail term has a full long label or the
unmarked fixed zero. Thus no tail term can enter the avoiding side of a marked
collision. The last display excludes one on the marked side too. For $`y\ge T_*+Z`$
use the $`h`$ auxiliary low representatives of total at most $`Z`$ giving $`y`$
modulo $`q`$, adding the remaining nonnegative multiple of $`q`$ to one. The other
$`h-1`$ occur at their original values by the auxiliary rules. There is overlap
since $`1000mhW+Z\lt P/(3m)`$. The tail has full $`h`$-fold sum modulo $`q`$ and
contains residue zero. Take $`T_*`$ as the next cutoff. It exceeds $`N`$ and the
earlier cutoff. The original prefix through $`B_0`$ is unchanged. An old term
lifted by a positive coefficient is at least $`P`$, and the new auxiliary and
regular terms are above $`B'`$.

Apply the gap step after each general mark step. At stage $`j\ge1`$ visit mark
number $`1+\nu_2(j)`$, where $`\nu_2`$ is the exponent of two. This index is at
most $`j`$ and visits every mark infinitely often. Take the union of the fixed
prefixes. Nonnegativity makes every achieved representation or omission permanent
once its target lies in the fixed prefix. Every finite equality belongs to some
prefix. Thus the union has full $`h`$-term coverage, protects all marks and, for
each mark $`b`$, has infinitely many omissions in $`2m`$-term sums avoiding $`b`$.

Every marked deletion remains a basis of order at most $`hb`$ by substituting $`b`$
copies of one for each deleted occurrence and padding with zeros. The omissions at
length $`2m`$ also exclude every shorter length by padding. Hence these deletion
orders are at least $`2m+1=2h-1`$. The existing upper bound on the limit superior
gives equality at all but finitely many marks and proves $`S(h)=2h-1`$.

If the $`m`$-fold sum were cofinite, fix a mark $`b`$ and $`h`$ other marks $`c`$,
then take a sufficiently large omission $`N`$ at $`b`$. Each $`m`$-term
representation of $`N-c`$ would have to use $`b`$, since otherwise adjoining $`c`$
and $`m-1`$ zeros contradicts the omission. Replacing one $`b`$ by $`c`$ shows that
$`N-b`$ has $`m`$-term representations using each of the $`h`$ marks in turn.
Protection forces all of them to appear in any one such representation. This is
impossible. Padding also rules out smaller orders, so the original basis has least
order $`h`$.

## Lean verification and finite checks

The argument above is a **written proof for review**. In Lean the
[marking step](GrekosExactMark.lean) is unconditional for $`h\ge3`$.
The [limit construction](GrekosExactLimit.lean),
[least-order argument](GrekosExactLeast.lean) and
[endpoint comparison](GrekosExactOrder.lean) require
`GrekosExact.GapExtension h`. The construction of an extension at every
stage, including the realization of the two validators, remains a written
argument. See the [local certificates](local-certificates.md) for formal
checks of the schedules, signed digit tests, joint decoding, pinning and
paired height coverage. In particular, [`GrekosCompose.pinning`](GrekosComposePins.lean)
bounds the number of corrected target digits needed to keep one candidate
absent, and [`GrekosHeight.guarded_cover`](GrekosHeightCover.lean) constructs
both rows once the numerical and incidence hypotheses hold.

Two other parts of the construction have separate formal checks.

* [Binary words](GrekosBinary.lean). The reading on a set of coordinates
  counts the words that are one throughout it. The theorem `unique` recovers
  a multiset of at most $`k`$ words from readings through degree $`k`$,
  including the empty reading. The theorem `glue_small` shows that such
  readings have a global realization if each restriction to at most
  $`k+1`$ coordinates does, for $`k\ge2`$. For $`k=0,1`$ it suffices to
  check $`k`$ coordinates. The theorem `glue` also gives agreement with
  every locally realizing multiset on its own coordinates. These are
  statements about the readings, without the computational time bounds.
* [Finite certificates](GrekosExactCertificate.lean). For every $`h\ge3`$,
  `gap_extension_iff` proves that the required extension property is
  equivalent to the existence of an `ExactCertificate` for each previous
  stage and chosen mark. The data specify a finite prefix, allowed tail
  residues, a new omission, finite coverage and small representatives.
  The [exact protection test](GrekosExactTailIff.lean) checks small sums
  directly and compares residues for sums with a tail term on both sides.
  This equivalence gives neither a uniform size bound nor the certificates
  for the construction above.

Here is how the [sufficient test](GrekosExactTail.lean) fits the proof.
Use the finite lifts as the prefix, $`T_*`$ as the threshold, and the
auxiliary representatives with zero tops and digits as the seeds. They
cover all residues and have total at most $`Z`$. Take the auxiliary
long rows with full profile. Their residues belong to the permitted
tail. The low collision argument forces every avoiding term of a
projected collision to be short, so each is bounded by
$`M_*=LP+(U+6)W`$ and $`mM_*\lt T_*`$. These are the conditions in
`TailGuard` and `TailCertificate`, together with the finite protection,
coverage and omission proved above.

From the repository root run

```sh
(cd lean && lake env bash ../research/grekos-exact-order/verify_orders.sh)
python3 -I -B research/grekos-exact-order/check_general.py
```

The [verifier](verify_orders.sh) rebuilds nine prior modules and
42 research modules, checks 158 theorem signatures and 32 further
statements, audits 158 results for axioms and runs `leanchecker`. With
Lean 4.35.0 the axiom reports used only `propext`, `Classical.choice`
and `Quot.sound`. The [Python check](check_general.py) tests endpoint
splits, clipping, capacities and guard inequalities for synthetic profiles
at orders 4, 5, 6, 7, 8 and 10 with digit lengths 2 and 4. It also checks
cancellation for two displaced rows at seven. It does not build either
validator or the basis.

Clear1nsight used OpenAI Codex in developing this proof and checking the low
groups, endpoint arithmetic, sparse coefficient sets, local certificates, omission
and transition to the periodic tail.
