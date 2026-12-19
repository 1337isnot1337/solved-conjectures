# A finite extension for a single protected element at order four

This is an intermediate lemma for [the endpoint question](README.md). It handles an arbitrary finite starting configuration at **one** mark. Its extra condition on short sums is designed for trying to make repeated omissions.

**Lemma.** Suppose $`E`$ is a finite set of integers and $`b\in E`$. Assume that on $`E`$ the number of occurrences of $`b`$ in a three-term sum is determined by the sum. There are arbitrarily large squarefree moduli $`M`$, a set $`A\subseteq G=\mathbb Z/M\mathbb Z`$ containing the image of $`E`$ injectively, and a residue $`n`$ such that

```math
4A=G,\qquad n\notin 6(A\setminus\{b\}),
```

and the same condition on three-term sums holds in $`A`$. The prime factors can all be required to exceed any given bound. Repetitions are allowed.

In particular, if we use four terms to represent $`n-s`$ for a sum $`s`$ of two elements different from $`b`$, we are forced to use $`b`$. The difficulty is that sometimes we are forced to use it twice. We arrange for those cases to be controlled by one four-term representation of $`n-2b`$.

**Limits.** This lemma does not prove $`S(4)=7`$. It imposes no protection at a second element of $`E`$, and does not supply the transitions between successive integer cutoffs.

## A device for controlling incomplete rows

A row type $`a`$ has $`r_a`$ labelled slots. There are finitely many types. In a new cyclic factor $`H`$ we want functions

```math
f_{a,j}:H\longrightarrow H,\qquad
\sum_{j=1}^{r_a}f_{a,j}(z)=z.
```

Fix a finite list of integer constants and a bound $`K`$. The functions can be chosen to have this property. If a signed sum of at most $`K`$ outputs equals a listed constant, then at least one of the following holds.

1. One sign uses every slot of some one type, possibly **at different inputs**.
2. The positive and negative occurrences balance at each type and slot after forgetting the inputs.

This is a version of the [Haight–Ruzsa construction](https://arxiv.org/abs/1604.03015). Here are details to make explicit what survives projection. Work in products of distinct prime fields with primes greater than $`2K+5`$ and any prescribed bound. Use the Chinese remainder theorem at the end.

Collect a signed pattern into coefficients on triples $`(a,z,j)`$, discarding zeros. We only have to prevent equality when neither alternative holds. For such a pattern every nonzero vector at a pair $`(a,z)`$ is nonconstant, even modulo the primes in use. A nonzero constant vector would use every slot with one sign. Both failures persist on projecting the inputs to a smaller group, because the signed counts by type and slot are unchanged, and projection followed by cancellation cannot create a full set of positive or negative slots.

Induct on the number of pairs $`(a,z)`$ in the support. Start with any prime factor and any functions with the given sum. Support zero is vacuous. At step $`d`$ assign a fresh prime to each old pattern of support $`d`$ failing both alternatives, for each listed constant $`u`$. Retain all earlier coordinates. In the new coordinate use, above an old pair $`(a,z)`$, the vector of functions $`vZ+w`$ of the new input coordinate $`Z`$. Require that $`v`$ has sum one and $`w`$ has sum zero. For the coefficient vector $`q`$ of a supported pair require in addition

```math
q\cdot v=0,\qquad q\cdot w=0,
```

except that at one supported pair require $`q\cdot w=u+1`$ instead. The two linear forms are independent by nonconstancy. These choices are made separately in each new coordinate.

For a pattern with support at most $`d`$ upstairs, projection either reduces the support below $`d`$, when an old coordinate already excludes equality, or maps the supported pairs injectively onto a listed pattern. Then the indicated coordinate gives $`u+1`$ in place of $`u`$. Continuing through $`K`$ proves the assertion.

We will apply the device with $`K=6`$. A type may record an entire input **in an earlier group**. In a new factor its input is just the desired sum of the slots in that factor. We can use separate copies of the device in different factors and make exceptions in some factors. An equation can be tested in any factor in which every participating slot obeys the device and all other terms are fixed integer constants. In all applications include every signed combination of at most twenty of the fixed integers below in the list, including zero. The number twenty is only a convenient allowance for moving constants to the other side.

## Fixed integers and private slots

Write $`D=\{1,2,3,4\}`$. Take four new independent integer labels $`p_i`$ and set

```math
p_I=\sum_{i\in I}p_i,\qquad R=p_D,\qquad n=2b+R.
```

For each two-element $`I\subset D`$ let $`J=D\setminus I`$ and $`y_I=n-p_I=2b+p_J`$. Make the following rows of fixed integers in **two copies**, numbered 1 and 2.

* For every $`k\in J`$, a long row with four slots indexed by $`D`$ and sum $`y_I`$.
* For every $`k\in I`$, a short row with three slots and sum $`y_I-b=b+p_J`$. Two slots are indexed by the members of $`I`$ and the third is auxiliary.

Give each row independent private labels for all but its last slot, fixing the last by its sum. Call the union of all these slots, $`E`$ and the four $`p_i`$ the fixed set $`F`$. All these formal labels can be realized by distinct integers so that every equality tested below between fixed quantities must be an identity. Indeed there are finitely many tests with bounded coefficients. Avoid the finitely many nonidentity affine equations by using sufficiently large successive powers of a common integer for the independent labels. A sufficiently large first prime preserves all these tests.

The following checks will be useful both for $`F`$ and for its subsets. In a putative identity, after cancellation, the private coefficients force each row used to occur in full, with one sign. The four $`p_i`$ are independent of one another and of $`E`$.

* An equality of two sums of at most two terms per side, of equal lengths, preserves the multiplicity of $`b`$. A pair of different $`p_i`$ has no other representation by two terms. The assertion on $`E`$ for shorter sums follows by padding.
* A three-term sum $`b+t`$, with $`t`$ a two-term sum, can equal a triple avoiding $`b`$ only when that triple is one short row and $`t=p_J`$ for its corresponding $`J`$. In fact no private row fits alongside $`b`$, and cancellation of a common term would give an impossible shorter equality.
* The only four-term representation of $`R`$ is by the four $`p_i`$. A complete long row has a different sum. A complete short row would need one more term equal to $`p_I-b`$, impossible by pair uniqueness at $`b`$.
* A six-term sum equal to $`n`$ avoiding $`b`$ must consist of a long row and the complementary $`p_i`$ for $`i\in I`$, or two short rows with complementary index sets. Without private rows the four $`p_i`$ leave $`2b`$ for the other two terms, impossible. With a short row the remaining triple must sum to $`b+p_I`$, so the preceding triple check applies.

We use ordinary reduction of fixed integers in every factor. When a slot is allowed to vary in a factor below, its variation means the difference from this fixed reduction.

## A first group with just one representation of $`R`$

We first construct a group $`L`$ with an available set $`U`$ containing $`F`$. All finite sets in the construction are unions of labelled outputs. The following are the needed properties.

1. Pair sums determine the number of copies of $`b`$. Each pair $`p_I`$ with $`|I|=2`$ has just its indicated representation. The only four-term sum equal to $`R`$ is the indicated one, even allowing $`b`$.
2. For every $`x\ne R`$ we have four additional slots summing to $`x`$. For every $`x`$ with $`n-x\in 2(U\setminus\{b\})`$ we have three additional slots summing to $`x-b`$.
3. A nonempty positive sum of at most two additional slots cannot equal a listed fixed constant. In particular additional slots are disjoint from $`F`$.

Here and below, statements about uniqueness concern the elements used, disregarding order.

Start with a first prime large enough for the fixed tests. For each target residue on this prime split it into four slots arbitrarily, and split the target minus $`b`$ into three slots arbitrarily. Use one type per target residue and length. Adjoin a factor given by the device to form a preliminary group $`P`$, keeping these first coordinates. In $`P`$ supply both splits for every target $`x`$, with sums $`x`$ and $`x-b`$ respectively. Adjoin $`F`$ to the outputs and call this set $`V`$.

No sum of two outputs can be a listed constant, and an individual output cannot be one either. A pair equality changing the multiplicity of $`b`$ is impossible. Indeed compare $`b+e`$ with a pair avoiding $`b`$. The device forces the output counts to balance, since neither side can contain a full type. If an output is present, matching its slot makes the first coordinates equal. Then the other fixed term on the right would have to equal $`b`$ on the first prime, which separates the fixed labels. If there are no outputs the fixed tests apply directly. This proves pair uniqueness at $`b`$ in $`V`$.

Enlarge $`P`$ by five new factors, using the device independently in each, to get $`L`$. Use $`F`$ as fixed elements. For the additional slots record the full $`P`$-target and the length in the type, using the corresponding preliminary outputs on $`P`$.

* Supply the four slots for all $`x\ne R`$. When $`x`$ projects to $`R`$ in $`P`$, take a factor $`k`$ among the five where $`x`$ differs from $`R`$, and record it too in the type. In this factor only, give the first slot the coordinate of $`x`$ and the others zero. Elsewhere use the device for the sum $`x`$.
* Supply the three slots of sum $`x-b`$ whenever the projection of $`n-x`$ to $`P`$ belongs to $`2(V\setminus\{b\})`$. Use the device in all five new factors.

A relation with at most four occurrences has a new factor with no exception. Pair uniqueness follows by projection to $`P`$, since the additional slots all project away from $`b`$, and a pair of the $`p_i`$ already has unique representation there. Property 3 holds by the device. The projections also give the required availability of triples, since every member of $`U`$ other than $`b`$ projects away from $`b`$.

For a four-term sum equal to $`R`$ using additional slots, the device requires a complete type. Four slots of one type would force $`x=R`$ in $`P`$, and then in the common exceptional factor their sum differs from $`R`$, even with different inputs. Three slots of one type and a term $`e`$ force $`n-x=b+e`$ in $`P`$, contrary to pair uniqueness and the condition on those slots. The fixed check treats sums without additional slots. This proves all three properties.

## Four directions

For each of two further enlargements adjoin four fresh cyclic factors indexed by $`D`$. In each enlargement let $`p_i`$ vary arbitrarily in factor $`i`$ alone, keeping all its previous choices. Thus in the first enlargement the available forms of $`p_i`$ have one free coordinate. In the second they have two, one in each new layer. Elements of $`E`$ stay fixed throughout.

In enlargement number $`a`$ use the fixed rows of copy $`a`$ with the following variations in the four new factors. All their earlier coordinates are fixed.

* In a long row with index $`k\in J`$, slot $`i`$ varies in factor $`i`$ alone. Slot $`k`$ must have **nonzero** variation there.
* In a short row with index $`k\in I`$, the two indexed slots vary only in their own factors and the auxiliary slot stays fixed. Slot $`k`$ must have nonzero variation.

When the projection of a target is $`y_I`$, these rows account for every lift, with one exception covered by the four-term sum $`2b+p_J`$ itself. Indeed, relative to the fixed target $`y_I`$, a nonzero difference in $`J`$ gives a long row. If the differences on $`J`$ vanish but one on $`I`$ is nonzero, use a short row and $`b`$. If all differences vanish use the fixed $`2b+p_J`$.

Here are three consequences for equations involving only the fixed elements and the varied slots of the current copy. Project to the first prime to obtain the fixed identities.

* In a triple equality $`b+t`$ with the other side avoiding $`b`$, a short row of the current copy would require $`t=p_J`$ at the first prime. Any variations of those two $`p_i`$ in the current factors are confined to $`J`$, whereas the row has a nonzero variation in $`I`$. So this equality is impossible.
* The four terms summing to $`R`$ must be the four $`p_i`$, with every variation zero by their separate coordinates.
* In a six-term sum for $`n`$ avoiding $`b`$, a current long row cannot be completed by $`p_I`$ because of the nonzero variation on $`J`$. Two complementary current short rows cannot work either, since their nonzero variations have disjoint supports.

We will use the last conclusion only when there are no fixed private rows from a different copy among the terms.

## The first enlargement

Let $`W`$ be the following set in the first enlargement of $`L`$. Include $`E`$, the varied $`p_i`$, the varied rows of copy 1 and the still fixed rows of copy 2. Also use **regular rows** as follows. In these rows the earlier slots are the additional slots in $`U`$. Each type records the earlier target $`x\in L`$ and the length. Supply every lift of the indicated sum by the device in all four new factors.

* For every $`x\ne R`$ use length four and sum $`x`$.
* When $`s=n-x\in 2(U\setminus\{b\})`$ but $`x-2b\notin 2U`$, use length three and sum $`x-b`$.

There is no need for a regular short row in the case excluded by the last condition. In that case $`s+(x-2b)=R`$ consists of four terms, so $`s=p_I`$ and $`x=y_I`$. Copy 1 deals with these lifts.

We check the following facts about $`W`$.

**Projection.** All elements project into $`U`$ and only $`b`$ projects to $`b`$. A sum of one or two regular slots cannot be a listed fixed constant in $`L`$, by property 3. A form of $`p_i`$ is the only kind of element projecting to $`p_i`$. Pair sums recover the multiplicity of $`b`$ by projection. Every representation of $`R`$ by four terms uses the indicated $`p_i`$ by projection, and then has all variations zero. In particular any two-term representation of $`p_I`$ is the indicated one, by appending $`p_J`$.

**Triples.** Suppose $`b+t`$ with $`t\in 2W`$ equals a triple avoiding $`b`$. The only possibility is a fixed short row of copy 2, with $`t=p_J`$ for that row.

If no regular slot occurs this follows from the fixed checks and the variations. In particular a fixed short row requires both variations of the matching $`p_i`$ to be zero. If exactly one regular slot occurs, projection to $`L`$ is impossible, since all the other terms project to fixed integers. With at least two regular slots, at most three occurrences can vary in individual factors, so test the equation in an untouched factor. A balance of all regular type and slot counts would allow cancellation of these slots after projection to $`L`$. This would contradict pair uniqueness at $`b`$ there, since at least one slot cancels. The only remaining possibility from the device is a full regular short row on the side avoiding $`b`$. But then projection gives $`x-2b=t\in 2U`$, which was excluded.

**Availability for the next enlargement.** Every target whose $`L`$-projection differs from $`R`$ has a regular four-slot representation. Every target projecting to $`R`$ is supplied by the varied $`p_i`$. We also need the following fact. If

```math
s=n-x\in 2(W\setminus\{b\}),\qquad x-2b\notin 2W,
```

then $`x-b`$ is supplied either by a regular triple or by a varied short row of copy 1. Indeed write bars for projection to $`L`$. When $`\bar x-2b\notin 2U`$, the regular choice works since $`\bar s`$ is a pair avoiding $`b`$. Otherwise $`\bar s=p_I`$ and $`\bar x=y_I`$. The pair giving $`s`$ must be two forms of $`p_i`$ for $`i\in I`$. Thus the differences of $`x`$ from $`y_I`$ are supported on $`I`$. They cannot all be zero, since then $`x-2b=p_J`$. This gives the required short row.

## The last enlargement

Construct $`A`$ using $`E`$, all continued variations of the $`p_i`$ and the varied rows of copy 2. Add the following regular rows with types recording the target $`x\in W+W+W+W`$ in the preceding group and the length. In each case use a single choice of earlier slots as just obtained and apply the device in all four new factors to supply all lifts.

1. If $`s=n-x\notin 2(W\setminus\{b\})`$ and $`x`$ does not project to $`R`$ in $`L`$, use a four-slot row of sum $`x`$.
2. If $`s\in 2(W\setminus\{b\})`$ and $`x-2b\notin 2W`$, use a three-slot row of sum $`x-b`$.

Targets projecting to $`R`$ in $`L`$ are all covered by the continuing variations of the $`p_i`$. If both $`s\in 2(W\setminus\{b\})`$ and $`x-2b\in2W`$, then the representation of $`R`$ in $`W`$ forces $`s=p_I`$ and $`x=y_I`$ exactly. Use the variations of copy 2 or the fixed $`2b+p_J`$ as described above. This proves $`4A=G`$.

Every element projects into $`W`$, and only $`b`$ projects to $`b`$. In particular pair uniqueness at $`b`$ holds. A regular slot of this last enlargement projects in $`L`$ either to an additional slot there or to a private slot of copy 1. The latter is possible for the second choice of row. No positive sum of one or two such projections can equal a signed combination of at most ten elements of $`E`$, the $`p_i`$, the private slots of copy 2 and $`n`$. If there is an additional slot this follows from property 3, moving any copy 1 term to the other side. Otherwise it follows because fewer than three slots cannot complete a private row of copy 1. The same observation applies to a single regular slot with a negative sign.

For a triple equality $`b+t`$ with the other side avoiding $`b`$, no regular slot is possible singly by the observation. With at least two regular slots use an untouched factor as in the first enlargement. Balance after projection would contradict pair uniqueness in $`W`$. A full regular short row would give $`x-2b\in 2W`$, excluded by its definition. With no regular slots the fixed identities and the nonzero variation in copy 2 exclude the equality. Any unequal multiplicities of $`b`$ in two triples could now be reduced to this case by cancellation and padding both sides with a common term different from $`b`$. Thus multiplicity is determined.

Finally suppose that six terms avoiding $`b`$ give $`n`$. With no regular slots the variation check excludes this. One or two regular slots contradict the preceding observation. With at least three regular slots some new factor is untouched by the other variations. The device forces a full regular type there.

* For a long type the other two terms project to a representation of $`s`$ avoiding $`b`$ in $`W`$. This contradicts choice 1.
* For a short type the other three terms project to a triple avoiding $`b`$ with sum $`b+s`$ in $`W`$. By the triple check for $`W`$, this forces $`s`$ to be a pair of the fixed $`p_i`$. Hence $`x-2b=R-s\in 2W`$, contradicting choice 2.

This proves the lemma. All the groups used are products of distinct, arbitrarily large prime fields.

## Self-review

The device is used only to force slots of one **type**. Their input coordinates in the factor being tested need not agree. The sum after projection to the earlier group is nevertheless prescribed, because that group’s target was part of the type. The one use of a varying coordinate to exclude an entire sum in $`L`$ uses a single slot for that coordinate. The final two enlargements use separate copies of the private rows so that the last observation about one or two regular slots really does have independent private labels available.

The optional [Python check](check_extension.py) uses 176 integer labels for a sample starting set. It tests all 908,600 triples avoiding the mark, finds exactly the 24 intended exceptions among the fixed labels, tests the four-term representations by pairing and checks 1,536 choices of supports in the two enlargements. It does not construct the very large cyclic groups or substitute for the general argument.

This is a written research argument with self-review only. There is no independent or formal verification.
