# Symmetric bases with sharp deletion orders

Let $`G`$ be an infinite abelian group of cardinality $`\kappa`$. Write $`rX`$ for sums of exactly $`r`$ elements of $`X`$, with repetitions allowed and $`0X=\{0\}`$. To distinguish dilates, write $`d\cdot G=\{dg:g\in G\}`$.

**Theorem.** Fix $`h\ge2`$. Assume either

* $`|d\cdot G|=\kappa`$ for every $`1\le d\le 2h-1`$, or
* $`G`$ has exponent two.

There is a symmetric set $`A=-A`$ containing zero with $`hA=G`$ such that, for every $`F\subseteq A`$ with $`0\lt |F|\lt\kappa`$,

```math
\left|G\setminus(2h-2)(A\setminus F)\right|=\kappa,\qquad
(2h-1)(A\setminus F)=G.
```

In particular, the least order giving a cofinite sumset after each such deletion is exactly $`2h-1`$. Cofiniteness at any smaller positive length would give cofiniteness at length $`2h-2`$ by translating by a fixed sum.

## The two conditions to preserve

Grow a symmetric set $`E`$ from $`\{0\}`$. Keep a list of marked pairs $`(b,y)`$ of elements already present. Require the following.

1. **Short zero sums pair off.** In any list from $`E`$ of even length at most $`2h-2`$ and sum zero, the entries can be partitioned into pairs of sum zero.
2. **Marked omissions persist.** For each marked pair,
   ```math
   b+y\notin(2h-2)(E\setminus\{b\}).
   ```

In the first condition, self-inverse elements pair with another copy of themselves. In the second, only $`b`$ is deleted. Initially the list of marked pairs is empty.

Here are the three operations. At their input, both $`E`$ and the list have size less than $`\kappa`$.

* Adjoin a symmetric set containing a representation of a missing element of $`hE`$ by $`h`$ terms.
* Adjoin a symmetric set containing a representation of any prescribed element by $`2h-1`$ terms, all outside $`E`$.
* Adjoin $`y,-y`$ with $`y\notin E`$ and mark $`(b,y)`$ for **every** $`b`$ in the old $`E`$.

The first two operations protect the existing omissions. The third uses condition 1 to create new ones.

## Choosing group elements

We work with integer coefficients in the first case of the theorem and coefficients modulo two in the second. We can avoid any collection of fewer than $`\kappa`$ affine equations in finitely many variables, each having a nonzero coefficient, provided the integer coefficients in the first case have absolute value at most $`2h-1`$.

It suffices to handle one variable. Choose variables in order and avoid each equation at its last nonzero coefficient. For one variable $`x`$, collect the forbidden values of each $`dx`$ in a set $`F_d`$ of size less than $`\kappa`$, normalizing signs. In exponent two there is just the multiplier one. In the integer case induct on the number of multipliers, starting with none. For one of them, $`d`$, choose $`u`$ with $`du\notin F_d-F_d`$ by the dilate hypothesis. Use induction to choose $`x`$ with

```math
ex\notin F_e\cup(F_e-eu)
```

for each other multiplier $`e`$. Both $`x`$ and $`x+u`$ work for the others, and at least one works for $`d`$. This proves the assertion without assuming that the multiplication maps are injective.

In each operation there are fewer than $`\kappa`$ equations to consider. We use lists of bounded length made from old elements and finitely many new symbols, with at most one existing mark or old element as a parameter. Finite products of these cardinalities are still less than $`\kappa`$.

## Adjoining representations

For a target $`z`$, use $`L=h`$ if $`z\notin hE`$ and we want to fill that gap. Use $`L=2h-1`$ for the second operation, with no restriction on $`z`$. Adjoin all $`\pm x_i`$ for $`1\le i\le L`$, subject to

```math
x_1+\cdots+x_L=z.
```

Test every possible zero sum in condition 1 and every possible equality in condition 2 using these symbols and old elements. For the latter only test representations avoiding the old $`b`$. Require also $`x_i\notin E`$, so that all signs are new. Substitute $`x_L=z-\sum_{i\lt L}x_i`$. An equation with original coefficient vector $`(c_1,\ldots,c_L)`$ on the symbols now has coefficients $`c_i-c_L`$. Their absolute values in the integer case are at most $`2h-2`$, the number of available summand positions. The avoidance argument excludes every equation except those with constant original coefficient vector. In particular it excludes each collision with an old element, since $`L\ge2`$.

If the common coefficient is zero, the new terms pair off. Indeed for each symbol its two signs balance in the integer case, and its total multiplicity is even in exponent two. In condition 1 the remaining old entries pair off as well. In condition 2 replace each cancelled pair by $`e,-e`$ for an old $`e`$ with both signs different from $`b`$. Such a pair exists because a mark $`(b,y)`$ was created with $`\pm y`$ outside the set then containing $`\pm b`$. This would give an old forbidden representation.

A nonzero common coefficient uses at least $`L`$ positions. For $`L=2h-1`$ this is impossible. For $`L=h`$ the common coefficient is $`1`$ or $`-1`$, since $`2h`$ positions are unavailable. Remove cancelling pairs of new terms. What remains of the new terms sums to $`\pm z`$, and the number of old summands in the test is at most $`h-2`$.

* In condition 1, symmetry would put $`z`$ in a sum of at most $`h-2`$ old elements.
* In condition 2, moving the old summands to the other side and using symmetry would put $`z`$ in a sum of at most $`h`$ old elements, counting $`b`$ and $`y`$.

In either case padding with zeros gives $`z\in hE`$, a contradiction. This proves both operations.

## Creating omissions

Adjoin $`\pm y`$ outside $`E`$. In all the old tests avoid every equation with nonzero coefficient on $`y`$. Common coefficient zero works as before. For every $`b\in E`$ also test

```math
b+y=t_1+\cdots+t_{2h-2},\qquad
t_i\in(E\cup\{y,-y\})\setminus\{b\}.
```

The coefficient after moving $`y`$ to the right has absolute value at most $`2h-1`$. Avoid all the equations for which it is nonzero. Otherwise the new terms on the right reduce to a single $`y`$ after cancelling pairs. Cancel this against the left. The remaining old terms sum to $`b`$ and have odd length at most $`2h-3`$. Adjoin $`-b`$ to this list. Condition 1 pairs that occurrence with a term equal to $`b`$, which was forbidden. Hence all the new marks are valid.

## Iteration and order

Index stages by ordinals less than the initial ordinal of $`\kappa`$. List the elements of $`G`$ so that each occurs $`\kappa`$ times, using a bijection with $`G\times\kappa`$. At the stage for $`z`$, first fill its gap at length $`h`$ if necessary. Then give it a fresh representation of length $`2h-1`$ and perform the operation creating omissions. At limits take unions. Both conditions persist because every failure uses only finitely many entries and a mark, if any. Each stage adds boundedly many elements, and all marks are pairs of elements. Thus the sizes before every stage are less than $`\kappa`$, including for singular $`\kappa`$.

In the union $`A`$, each $`b`$ has $`\kappa`$ distinct omissions $`b+y`$ from later stages. For each $`z`$ the $`\kappa`$ long representations have pairwise disjoint supports. Deleting $`F`$ hits fewer than $`\kappa`$ of them, and the omissions for any $`b\in F`$ persist. This gives both asserted sumsets.

The original order is exactly $`h`$. For $`h\ge3`$, if $`(h-1)A`$ were cofinite, [Lambert, Lê and Plagne, Theorem 7](https://arxiv.org/pdf/1508.02662#page=5) would give order at most $`2h-2`$ after all but finitely many singleton deletions. For $`h=2`$ a cofinite set remains cofinite after a singleton deletion. Both conclusions contradict the construction.

## Size over the integers

For $`G=\mathbb Z`$ the omissions can be made arbitrarily large and positive at every mark. At each finite stage take $`y`$ sufficiently large in the last operation. The construction can also meet any prescribed nondecreasing bound $`f(X)\to\infty`$ on $`|A\cap[-X,X]|`$ for all sufficiently large $`X`$. Before each stage choose a new cutoff larger than all previous absolute values, with $`f`$ there at least the current size plus $`6h`$, an upper bound for the number of new elements. Forbid absolute values up to that cutoff in every operation at this stage. These are finitely many additional nonconstant equations. The count between two successive cutoffs is bounded by the size just after the earlier stage. The argument uses both signs essentially.
