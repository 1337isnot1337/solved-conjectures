# Making one integer indispensable

Fix $`w\ge4`$ and put $`h=w+1`$. Use the set $`R`$ of the [sparse Sidon lemma](reservoir.md), possibly with finitely many elements removed. Write $`jE`$ for the sums of exactly $`j`$ elements of $`E`$, with repetition, and $`j^{\wedge}E`$ for sums of $`j`$ distinct elements.

## The stage lemma

Let $`O`$ be finite, nonnegative and disjoint from $`R`$, with $`O\cup R`$ Sidon. Suppose $`O`$ represents every residue modulo $`Q\ge5`$ and $`b\in O`$ is the only member of $`O`$ in its class. Choose a residue $`c\not\equiv b\pmod Q`$ and put $`T=\{t\in R:t\equiv c\pmod Q\}`$. Suppose $`h^{\wedge}(O\cup T)`$ contains every integer at least $`N`$.

Given any lower cutoff $`M`$, there are arbitrarily large $`n\equiv b+hc\pmod Q`$ and a set $`B`$ with the following properties.

* $`B`$ consists of $`O`$, a subset of $`T`$ containing all its members up to $`M`$ and all its members above $`n`$, a finite set $`U\subset R\setminus T`$ above $`M`$, and a finite set $`P`$ of new positive integers in $`(M,n]`$ of class $`c`$.
* $`O\cup R\cup P`$ is Sidon, and $`P`$ is disjoint from $`O\cup R`$.
* $`h^{\wedge}B`$ still contains all integers at least $`N`$, but $`n\notin(h+1)(B\setminus\{b\})`$.
* $`U`$ is fixed before choosing $`n`$, and $`|P|`$ is bounded independently of $`n`$. Every member of $`P`$ exceeds $`n/(2w)`$.

Here and below all congruences in one stage are modulo $`Q`$. The idea of making sums miss a selected integer by working in one residue class and prescribing some exceptional sums comes from [Guillabert and Camelo](https://arxiv.org/abs/2612.07791v1). See also [AAdityaisme's order-five construction](https://github.com/AAdityaisme/open-math-problem/blob/54ad63b49fad50ca91f5117bcb874172e3512e50/erdos-881/order5-proof.tex) and [He's order-twelve construction](https://doi.org/10.5281/zenodo.25036630). We use three auxiliary summands and a sparse infinite set to handle small orders.

## Choosing auxiliary elements

For each class other than $`b,c`$ choose three distinct elements of $`R`$ in that class, above $`M`$. These form $`U`$. Require the following extra property. In any equality between sums of at most five elements on each side from $`O\cup U\cup T`$, using at most two occurrences from $`T`$ in total, the two sides have identical multiplicities on $`U`$.

This is possible by choosing one element at a time. If an equality first violates the requirement, cancel equal occurrences and take the last chosen element with nonzero net coefficient. The other entries from $`O`$ and earlier choices give finitely many fixed possibilities. Including at most two entries of $`T`$ gives an equation in at most three distinct variables in $`R`$ with nonzero coefficients after grouping and cancellation. The new element cannot be in $`T`$. Property 2 of the lemma excludes only finitely many choices, and property 3 provides infinitely many in the required class.

Set $`F=O\cup U`$ and $`F'=F\setminus\{b\}`$. Every residue is a sum of two allowed classes for $`U`$, since the allowed set has size $`Q-2\gt Q/2`$. It is also a sum of three. We can realize either sum by distinct members of $`U`$, including when classes repeat.

## The exceptional sums

The obstruction we must enforce is the absence of $`n`$ from sums of $`w+2`$ terms avoiding $`b`$. There must be at least two terms from $`F'`$ in any such sum. With none the residue would be $`(w+2)c`$, and with one it would require a term congruent to $`b`$.

Consequently the only forbidden sums with a full $`w`$ terms of class $`c`$ are

```math
H=\{n-p-q:p,q\in F',\ p+q\equiv b+c\}.
```

For $`g`$ to be represented by $`h`$ terms, one would normally use $`x\in O`$ in the class $`g-wc`$ followed by $`w`$ terms from $`T`$. If $`g-x\in H`$, the required number has the form

```math
g=n-p-q+x,\qquad p,q\in F',\quad p+q\equiv b+c,\quad x\in O.
```

Prepare for **every** such triple. Choose three distinct summands in $`F`$ with sum $`Y\equiv g-(w-2)c`$ by the following rules.

* If $`x`$ equals $`p`$ or $`q`$, take $`b`$ and two members of $`U`$.
* Otherwise take three members of $`U`$.

The choices can be fixed before $`n`$ since its residue is prescribed. Put

```math
s=p+q-x+Y,\qquad K=n-s=g-Y.
```

Let $`\mathcal S`$ be the finite set of the resulting values of $`s`$. We will supply each $`K`$ by a group of $`w-2`$ new terms in class $`c`$. A single group suffices for equal values of $`s`$.

**Why a whole group cannot complete the forbidden sum.** No $`s\in\mathcal S`$ is a sum of four terms from $`F'\cup T`$. Such a sum $`D`$ would contain at most two terms from $`T`$ by the residue calculation after adjoining the group, whose residue is $`(w-2)c`$.

If $`x`$ cancels against $`p`$ or $`q`$, write $`s=y+b+u+v`$ with $`y\in F'`$ and $`u,v\in U`$. The auxiliary property forces $`D`$ to contain $`u,v`$. The remaining two terms would sum to $`y+b`$ without $`b`$, contradicting the Sidon condition. In the other case $`x+D=p+q+Y`$. Since $`x\in O`$, the three terms in $`Y`$ must occur in $`D`$. The last term $`d`$ would satisfy $`x+d=p+q`$ with $`x`$ different from both $`p`$ and $`q`$. This too contradicts the Sidon condition.

## Prescribing the groups

Write $`k=w-2\ge2`$. Take $`n`$ arbitrarily large in the given progression. When $`k=2`$ first exclude every $`n`$ for which some $`n-s`$ belongs to $`2(O\cup R)`$. There are $`O(X^{2\alpha})=o(X)`$ such exclusions up to $`X`$ by nonnegativity and property 1. Infinitely many choices remain.

For each $`s`$ independently sample $`k-1`$ labeled integers in class $`c`$ uniformly within $`n/(4k^2)`$ of $`n/k`$. Fix the last label by requiring sum $`n-s`$. Its residue is correct and all labels are in $`(n/(2w),n]`$ for sufficiently large $`n`$. A linear expression in the labels becomes constant in the free choices precisely when its coefficients are constant throughout each group. Otherwise, condition on all free choices except one having nonzero coefficient. Hitting any fixed set of $`o(n)`$ integers then has probability $`o(1)`$.

There are only boundedly many patterns of label positions and coefficients in the tests that follow. All bounds can depend on the fixed stage data.

1. Avoid equal labels and avoid membership in $`O\cup R`$. Each comparison is nonconstant, and $`O\cup R`$ has $`o(n)`$ possible values up to $`n`$.
2. Avoid nontrivial pair collisions in $`O\cup R\cup P`$, where $`P`$ is the set of labels. After canceling common terms a new collision must involve a label. If the label expression is nonconstant, at most three other entries come from $`O\cup R`$. Their possible signed sums in $`[-4n,4n]`$ form a set of size $`o(n)`$ by property 2, even if the entries themselves are arbitrarily large. If the expression is constant, a whole group occurs on one side after cancellation. This requires $`k=2`$. The other side is then an old pair, excluded when choosing $`n`$, or a whole other group, excluded by distinctness of $`s`$.
3. Avoid every sum $`n`$ of $`w+2`$ terms from $`F'\cup T\cup P`$ involving a label. At most $`w`$ positions come from $`T\cup P`$. With nonconstant label expression at most $`w-1`$ positions come from $`T`$. The terms are nonnegative and at most $`n`$, giving $`O(n^{(w-1)\alpha})=o(n)`$ possible subtotals for those positions. In the constant case a whole group must occur. After it is removed the remainder is $`s`$, too small to contain any further label for large $`n`$. The four remaining terms were ruled out above.

The union of all failure events has probability $`o(1)`$. Fix a successful choice. The only forbidden representations still to be removed lie in $`F'\cup T`$.

## Thinning the old infinite set

For every $`1\le j\le w`$ forbid a multiset of $`j`$ entries of $`T`$ whenever its sum plus some $`w+2-j`$ terms of $`F'`$ equals $`n`$. Sums entirely in $`F'`$ are too small. Regard the distinct entries of each forbidden multiset as an edge on $`T`$. These edges have size at most $`w`$ and maximum degree bounded by a constant $`D`$ independent of $`n`$. Indeed, fix one vertex in an edge, the multiplicities, and the finite terms. The remaining sum equation has at most $`w-1`$ distinct variables and positive coefficients, so property 2 applies. The case of no remaining variables adds at most a bounded number of choices.

We claim that, for a sufficiently large **fixed** $`L\ge\max(M,2\max F,N)`$ and then for all sufficiently large $`n`$ as above, we can keep $`T'\subset T`$ such that

```math
T\cap[1,L]\subset T',\qquad T\cap(n,\infty)\subset T',
\qquad T'\text{ contains no edge},
```

and

```math
z\ge L/2,\quad z\equiv wc,\quad z\notin H
\quad\Longrightarrow\quad z\in w^{\wedge}T'.
```

To see this, remove the protected vertices up to $`L`$ **from the edges**. The resulting edges are nonempty since some term of each original edge exceeds $`n/(2w)`$ for large $`n`$. The degree bound stays valid. Those edges with fewer than $`w`$ distinct vertices number at most $`C_L`$, independent of $`n`$. Fix the finite terms, the protected entries and the multiplicities, and again apply property 2 to the remaining at most $`w-1`$ variables.

For each admissible $`z`$ use $`\lceil(\log z)^2\rceil`$ disjoint representations from property 3, choosing $`L`$ large enough for the lemma. A representation cannot contain a size-$`w`$ edge because its sum would be in $`H`$. Discard the representations containing any smaller edge. This discards none for $`z\le n/(2w)`$ and at most $`C_L`$ for larger $`z`$ by disjointness. Thus at least half survive for $`n`$ sufficiently large after $`L`$.

Independently mark each unprotected vertex up to $`n`$ with probability $`1/2`$. Keep a marked vertex unless it is in a wholly marked edge. Keep all protected vertices and everything above $`n`$. This gives an edge-free choice in the original sense. Each surviving representation has probability at least $`\rho=2^{-w(1+wD)}`$ to be kept. Indeed, mark its unprotected vertices up to $`n`$ and leave unmarked every other vertex of each reduced edge meeting those vertices. Every such edge has an outside vertex. This event involves at most $`w(1+wD)`$ coin tosses.

For fixed $`z`$ any one coin is involved in at most $`1+wD`$ of these events, since the representations are disjoint and it can affect only its own vertex and its neighbors. A greedy selection therefore retains a fixed positive fraction of events on disjoint coin sets. Events involving no coins hold automatically. The failure probability for $`z`$ is at most $`\exp(-a(\log z)^2)`$ for some $`a\gt0`$ independent of $`L,n`$. Choose $`L`$ so large that the sum of these bounds over $`z\ge L/2`$ is below one. This proves the claim with the stated order of choices.

## Completing the stage

Take $`B=F\cup T'\cup P`$. All representations of integers between $`N`$ and $`L`$ from the hypothesis remain available by nonnegativity. For $`g\gt L`$ choose $`x\in O`$ congruent to $`g-wc`$. Then $`z=g-x\gt L/2`$. If $`z\notin H`$ use the $`w`$ distinct entries of $`T'`$ and $`x`$. If $`z\in H`$ use the three chosen summands of $`Y`$ and the group for $`n-s`$. In both cases the $`h`$ entries are distinct. The forbidden sum is absent by the group tests and thinning. Enlarging $`n`$ past $`\max F`$ and $`2wM`$ gives all the assertions.

[Iteration and consequences](construction.md) · [Statement and scope](README.md)
