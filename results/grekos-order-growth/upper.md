# An upper bound of twice the order minus one

**Theorem.** Let $`h\ge2`$ and let $`A`$ be a set of integers bounded below such that $`hA`$ contains every sufficiently large positive integer. Then for all but finitely many $`a\in A`$, the sumset $`(2h-1)(A\setminus\{a\})`$ contains every sufficiently large positive integer.

All sums allow repetitions, and $`0A=\{0\}`$. Thus in [Grekos's notation](https://zenodo.org/records/8346384/files/a16int2005.pdf#page=5), $`S(h)\le2h-1`$. The key step is to show that infinitely many bad deletions would force $`(h-1)A`$ to contain translates of finite grids built from those same elements.

## Two uses of a missing sum

Write $`m=h-1`$ and $`B_c=A\setminus\{c\}`$. Suppose for a contradiction that the set $`C`$ of $`c\in A`$ for which $`(h+m)B_c`$ misses arbitrarily large integers is infinite.

1. **Reflection.** For every finite $`Y\subseteq mA`$ there are arbitrarily large $`z`$ such that $`z-Y\subseteq mA`$. Fix one representation of each member of $`Y`$ and choose $`c\in C`$ outside all those representations. Take $`n\notin(h+m)B_c`$ so large that $`n-y\in hA`$ for every $`y\in Y`$. Each such representation must use $`c`$, since appending the representation of $`y`$ would otherwise produce the missing sum. Remove one copy, giving the assertion with $`z=n-c`$.
2. **Adding a negative variable.** Suppose $`c\in C`$ and a finite set $`Y`$ satisfies $`Y\subseteq mB_c`$ and $`Y+c\subseteq(m+1)B_c`$. Then for any finite $`V\subseteq A`$ there are arbitrarily large $`z`$ with $`z+Y-V\subseteq mA`$. Indeed choose a sufficiently large omission $`n`$ at $`c`$ as above. In every representation of $`n-y`$ at least two terms must be $`c`$. If there were exactly one, replace it together with $`y`$ by the $`m+1`$ terms for $`y+c`$. Hence $`n-2c-Y\subseteq(m-1)A`$. Add $`V`$ to obtain a subset of $`mA`$, then apply reflection to this finite set. The reflecting constant can be chosen arbitrarily large after fixing $`n`$.

In both arguments the omission is chosen after fixing a finite set of inputs. No simultaneous omission at two different elements is required.

## Finding one position free of its own input

For a product of finitely many sufficiently large finite sets, any coloring with a fixed finite number of colors has a constant-color subproduct with each side of any prescribed finite size. To see this, induct on the number of sides. For one side use the pigeonhole principle. For more sides first restrict all but the last to finite sizes sufficient for the induction. Each element of the last side induces a color pattern on this finite product. Take enough elements inducing an identical pattern, then apply the induction to that pattern.

Consider an array of integers
```math
s=z+x_1+\cdots+x_p-y_1-\cdots-y_q+w,
```
where the variables $`x_i,y_j`$ range independently over pairwise disjoint finite subsets of $`C`$, and $`w`$ ranges over a fixed nonempty finite set $`W`$ of integers. Assume every entry is in $`mA`$ and greater than $`m`$ times the largest element of any of the variable sets. We call $`p`$ the number of positive positions. Suppose

```math
p>(m-1)|W|.
```

We show that, if the variable sets are sufficiently large, we may restrict each to any desired size $`N`$ and find **one** $`c\in C`$ such that the resulting set of entries $`Y`$ satisfies both hypotheses in step 2.

For each tuple of variables and each $`w`$ choose one representation of the entry by $`m`$ terms. At least one term exceeds all variable elements. Hence for a given tuple at most $`(m-1)|W|`$ of its distinct positive inputs occur among the chosen representations as $`w`$ varies. Color the tuple by a positive position whose input never occurs. Take a constant-color subproduct, with common color $`i`$, of side size at least

```math
N+m|W|N^{p+q}+1.
```

Keep $`N`$ values per side. There are at most $`m|W|N^{p+q}`$ terms in all chosen representations on this smaller product, counted with multiplicity. Take $`c`$ among the reserved values on side $`i`$ of the constant-color product outside those terms. Thus $`Y\subseteq mB_c`$.

For each retained tuple change $`x_i`$ to $`c`$ within the constant-color product. The chosen representation of the new entry $`s-x_i+c`$ avoids $`c`$ by its color. Append the old input $`x_i\ne c`$ to get $`s+c\in(m+1)B_c`$. This proves the required uniform assertion, including when two different tuples give the same entry.

## Growing the arrays

Say that a shape $`(p,q,W)`$ is available if for every finite side size $`N`$ and lower threshold we can form such an array in $`mA`$ with that size on every variable side, all entries above the threshold and above $`m`$ times the largest variable element. A shape with no variables simply requires translates of $`W`$ arbitrarily far out in $`mA`$. All sets used at a single application are finite.

* The shape $`(m,0,\{0\})`$ is available. Choose any $`m`$ disjoint finite sets from $`C`$, take their sums in $`mA`$ and apply reflection twice. This translates them arbitrarily far.
* If $`(m,q,\{0\})`$ is available, so is $`(m,q+1,\{0\})`$. Start with sufficiently large sides for the preceding argument and keep $`N`$ inputs on each. Step 2 adds a new negative variable in any finite subset $`V`$ of $`A`$. Choose $`N`$ fresh elements of $`C`$ for $`V`$, disjoint from all retained sides. The shift in step 2 can put every output above the required bounds.
* Thus the number of negative positions is unbounded. One reflection changes their signs. Fix all the original positive inputs to constants, absorbing them into the shift. This gives $`(p,0,\{0\})`$ for every $`p`$.
* More generally, if $`(p,0,W)`$ is available and $`p>(m-1)|W|`$, step 2 and the uniform assertion give $`(p,0,W-V)`$ for **any** nonempty finite $`V\subseteq A`$. In this step we keep the new values in the set of shifts. They do not have to be distinct from those previously used.

Consequently, for every nonempty finite $`D\subseteq A`$ and positive integer $`k`$ there are arbitrarily large $`z`$ with

```math
z-kD\subseteq mA.
```

Indeed choose $`p>(m-1)\max_{0\le j\le k}|jD|`$ in advance, and start with $`(p,0,\{0\})`$. Apply the last step $`k`$ times, always with $`V=D`$. Then fix the positive inputs. Repetitions in $`kD`$ are essential here.

## A line with no occurrence of its mark

Take $`d=(m+1)(m-1)+1`$ distinct elements $`a_1,\ldots,a_d`$ of $`C`$ and a further element $`e\in A`$ different from all of them. Use $`D=\{e,a_1,\ldots,a_d\}`$ and $`k=md`$ in the last assertion. For each $`t\in\{0,\ldots,m\}^d`$, the integer

```math
s(t)=z-\sum_{i=1}^d\big(t_i a_i+(m-t_i)e\big)
```

has a representation by $`m`$ elements of $`A`$. Choose one for each grid point, with $`z`$ large enough that each representation has a term larger than all the $`a_i`$. Thus at most $`m-1`$ of those marks occur at a point.

For every $`i`$ there are $`(m+1)^{d-1}`$ lines parallel to axis $`i`$. If each such line had a point whose representation used $`a_i`$, we would have at least $`d(m+1)^{d-1}`$ incidences of points with marks. But there are at most $`(m-1)(m+1)^d`$, a contradiction. This counts grid points, without any injectivity requirement on $`s(t)`$.

On a line free of its mark $`a_i`$, put $`s=s(t)`$ at $`t_i=m`$. At $`t_i=m-j`$ the value is $`s+ja_i-je`$, so appending $`j`$ copies of $`e`$ gives

```math
s+ja_i\in(m+j)B_{a_i}\qquad(0\le j\le m).
```

For every sufficiently large $`n`$, write $`n-s`$ as a sum of $`h`$ elements of $`A`$. At most $`m=h-1`$ terms equal $`a_i`$, since $`n-s>ha_i`$. If there are $`j`$ such terms, retain the others and append the representation of $`s+ja_i`$. This gives $`n\in(h+m)B_{a_i}`$, contradicting $`a_i\in C`$. The theorem follows.
