# Two nested selections

Let $`R_i\subseteq I`$ be $`N`$ indexed rows on $`h=|I|`$ columns.
Rows may repeat. Write $`J_i=I\setminus R_i`$ and, for a nonempty set
$`P`$ of indices, put

```math
 \phi(P)=|P|-\left|\bigcap_{i\in P}R_i\right|
        =|P|+\left|\bigcup_{i\in P}J_i\right|-h.
```

We seek $`\varnothing\ne P\subsetneq Q`$ with $`\phi(P)=d`$ and
$`\phi(Q)=d+q`$. Call this a nested selection at shift $`d`$ with gap $`q`$.

**Theorem.** Let $`q\ge1`$, $`d\ge q+1`$ and $`N\ge h+d+q-1`$.
If there is no nested selection, then $`N=h+d+q-1`$ and every row is full.
Conversely, full rows at that size fail since $`|Q|`$ would have to be
$`h+d+q`$. In particular $`N\ge h+d+q`$ suffices.

The proof builds on the [one-extra-row argument](nested.md#intersection-with-an-extra-row)
and the [two restrictions and ratio estimate](analytic.md#two-restrictions-and-a-ratio).
The degree induction follows the Frankl–Katona intersection lemma as
presented by [Bradač, Bucić and Sudakov, Proposition 6](https://people.math.ethz.ch/~sudakovb/sunflowers-turan-number.pdf#page=7).
Here equality in a shift-one count gives a strict bound at shift two
for every positive gap.

A selection with $`q`$ extra rows containing the first intersection
gives a nested selection by adjoining all the extras. Also, failure
of nested selection persists under both restrictions.

* Fix a row, intersect the others with it and decrease the shift by one
  when $`d\ge2`$. A nested selection would lift by adding the fixed index
  to both sets.
* Fix a row and one of its columns. Take the other rows through this
  column, intersect with the fixed row and delete the column. The shift
  stays the same. Adding the fixed index to both sets restores exactly
  one column to each intersection.

## The base at shift one

We claim that failure at shift one implies

```math
 N\le\max\{h+q,2h\}.
```

Induct on $`h`$. For $`h=0`$ the claim follows by counting. Suppose that
$`N\gt \max\{h+q,2h\}`$. Every selection with $`\phi(P)=1`$ must leave
an intersection of size $`t\ge q`$. Indeed, if $`t\lt q`$, there are
$`N-t-1\ge q`$ indices left. On the $`t`$ remaining columns choose
further indices at shift $`q-t`$ by [ordinary selection](large.md#a-set-selection-fact).
One can preselect $`q-t-1`$ rows, intersect each of $`t+1`$ more rows
with all the preselected rows, and apply Frankl–Katona to those $`t+1`$
rows. The further indices raise $`\phi`$ by exactly $`q`$.

In particular every row is nonempty. In a row of size $`k\lt q`$,
a column of degree $`D`$ must have $`D\le k`$. Otherwise the column
restriction has $`D-1\ge k`$ rows on $`k-1`$ columns. An ordinary
shift-one selection there would lift to a shift-one selection leaving
at most $`k`$ columns.

For $`k\ge q`$ apply induction to the column restriction to obtain

```math
 D-1\le\max\{k-1+q,2k-2\}\le2k-1.
```

Thus every incidence has $`D\le2k`$. Weighting an incidence by $`1/D`$
gives at least $`1/2`$ per row and at most one per column, contradicting
$`N\gt 2h`$.

**Equality when every row has size at least $`q`$.** If $`N=2h`$
and nested selection fails, every row then has size exactly $`q`$.
Indeed, the shift-one bound just proved applies to every column
restriction. The displayed estimate holds in each row, and for
$`k\gt q`$ it gives $`D-1\le2k-2`$. Such a row would contribute strictly
more than $`1/2`$, impossible since all rows contribute at least $`1/2`$.

## A strict estimate at shift two

Suppose that $`d=2`$, $`N=h+q+1+E`$ with $`E\ge0`$, and some row
is nonfull. Write $`s=\max_i|J_i|\ge1`$. We show that failure implies

```math
 N+2s\le2h.
```

Fix any row with $`s`$ omissions. The row restriction has $`u=h-s`$
columns and $`N-1=h+q+E\gt u+q`$ rows. By the shift-one bound
$`N-1\le2u`$. Suppose equality holds. Then $`u=q+E+s`$, and each
restricted row has size at least $`u-s=q+E`$. The equality case forces
$`E=0`$ and every restricted row to have size $`q`$.

Each other row therefore omits $`u-q=s`$ columns within the fixed row.
These are all its omissions, so its omission set is disjoint from that
of the fixed row. Now every row has $`s`$ omissions. Applying the same
argument with each row fixed in turn makes the omission sets pairwise
disjoint, impossible since $`Ns\gt h`$. Thus $`N-1\lt2u`$, as claimed.

## The bound from shift two onwards

For $`j=d-1\ge1`$ put $`C=q+j`$. For a failure with some nonfull row
and $`N\ge h+C`$ write

```math
 e=N-h,\qquad E=e-C,\qquad s=\max_i|J_i|,\qquad
 x=\frac{e+E/s}{h}.
```

We prove $`C(1+x)\le2q`$ by induction on $`j`$, choosing a counterexample
with the fewest columns at each step. The [ratio argument](analytic.md#two-restrictions-and-a-ratio)
applies because the failure persists under both restrictions and rules
out a selection with $`q`$ extras. If a column restriction still reaches
the row threshold and contains a nonfull row, its ratio must be smaller
than $`x`$ by minimality.
The reciprocal-degree estimate and the restriction to a row with $`s`$
omissions therefore give

```math
 h(E+1)\le s(C+E),\qquad (h-s)(1+y)\ge h(1+x),
```

where $`y`$ is the ratio at the preceding shift. The restricted excess
over its threshold is $`E+s\gt 0`$, so the restricted rows cannot all be
full. Since $`s\le h`$, the first inequality gives $`h\le sC`$. Hence
$`C(1+x)\le(C-1)(1+y)`$, proving the induction step for $`j\ge2`$.

At $`j=1`$ we have $`C=q+1`$. The strict estimate gives
$`h\ge C+E+2s`$. Consequently $`E+1\lt s`$ by the incidence inequality.
Also $`q\ge E+2`$, since otherwise $`C+E\le2(E+1)`$ would force
$`h\le2s`$. This excludes $`q=1`$. For $`q=2`$ we have $`E=0`$ and
$`3+2s\le h\le3s`$. Thus $`h\ge9`$ and $`x=3/h\le1/3`$, as required.

For $`q\ge3`$ multiply the desired inequality by $`sh`$. The difference
between its right and left sides is

```math
\begin{aligned}
2qsh-C(sN+E)
 &= (q-1)s(h-C-E-2s)+(C+2s)(s-E-2)
\\ &\quad +(q-3)\bigl(2(s-1)^2+s\bigr)+2(s-2)^2.
\end{aligned}
```

Every term is nonnegative. This proves the bound for all $`j\ge1`$.
For $`j\ge q`$ it would give $`x\le0`$, contrary to $`e\ge C\gt 0`$.
This proves the theorem.

## Application when the largest free set has size at most the first split

Use the [conditional support reduction](reduction.md) of
[PR 1920](https://github.com/1337isnot1337/solved-conjectures/pull/1920)
and the notation of the [two-split argument](two-levels.md#selection-facts).
Let $`I`$ be a largest free set with $`h=|I|\le a`$. Put $`q=b-a`$
and $`c=r-b\gt b`$. For every $`i\notin I`$ choose $`J_i\subseteq I`$
with $`\{i\}\cup J_i`$ safe. This is possible by maximality of $`I`$
and freeness of its subsets. The rows $`R_i=I\setminus J_i`$ have
$`d=c-h\ge q+1`$ and $`N=r-h=b+d\ge h+d+q`$.

Take the unions of the safe sets indexed by $`P`$ and $`Q`$, respectively.
They are nested safe sets $`U\subsetneq U'`$ of sizes $`h+\phi(P)=c`$
and $`h+\phi(Q)=c+q`$. Order $`V\setminus U'`$ first, then
$`U'\setminus U`$, then $`U`$. The two initial segments of sizes
$`a`$ and $`b`$ are exactly the complements of the two safe sets.
Safety of $`U'`$ excludes all targets after the first $`a`$ positions
at cost at most $`A`$. Safety of $`U`$ excludes all targets after the
first $`b`$ positions at cost at most $`D`$. This contradicts obstruction.

## Lean statements

[StarNestedSharp.lean](StarNestedSharp.lean) gives the selection theorem
`Stars.Extras.sharp_nested` and the boundary conclusion
`Stars.Extras.sharp_nested_rigidity`. In the [definition](StarSharpDefs.lean)
the row indexed by $`i`$ is $`I\setminus C(i)`$. The inclusion
$`P\subseteq Q`$ is automatically strict since $`q\gt 0`$.
The [equality case](StarSharpNestedEqual.lean) and
[strict estimate](StarSharpNestedStrict.lean) give the input for the
[scalar induction](StarSharpNested.lean).
