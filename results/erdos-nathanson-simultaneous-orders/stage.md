# One stage of the construction

Write $`h=w+1`$ with $`w\ge3`$. Use $`j^{\wedge}X`$ for sums of $`j`$ distinct elements and $`jX`$ when repetitions are allowed. This proves the stage lemma used in the [iteration](construction.md).

Suppose $`R`$ has the [sparse-set properties](sets.md). A finite set $`O`$ of nonnegative integers is disjoint from $`R`$ with $`O\cup R`$ Sidon. It represents every class modulo an admissible $`Q\ge7`$. The chosen $`b\in O`$ is alone in its class. Fix $`c\not\equiv b`$ and write $`T=\{t\in R:t\equiv c\}`$, using congruences modulo $`Q`$ throughout. Suppose $`h^{\wedge}(O\cup T)`$ contains all integers at least $`N`$.

We seek a large integer $`n\equiv b+hc`$, a bounded number of new labels $`W`$ and a thinned set $`R^*\subset R`$. With $`T^*=R^*\cap T`$ and $`B=O\cup W\cup T^*`$ we will have

```math
[N,\infty)\cap\mathbb Z\subseteq h^{\wedge}B,\qquad
n\notin (h+1)(B\setminus\{b\}).
```

The labels are outside $`O\cup R`$ and can all be taken above any prescribed cutoff $`M`$, with $`R^*`$ unchanged through $`M`$. We also ensure that $`O\cup W\cup R^*`$ is Sidon, that $`R^*`$ retains the sparse-set properties and that deleting any subset of $`O`$ can be compensated by two extra terms, in the sense specified below.

The residue obstruction and prescribed sums build on [Guillabert and Camelo](https://arxiv.org/abs/2612.07791v1). The [order-five proof in AAdityaisme's project](https://github.com/AAdityaisme/open-math-problem/blob/54ad63b49fad50ca91f5117bcb874172e3512e50/erdos-881/order5-proof.tex) also uses auxiliary elements with a Sidon condition and two group sizes. Our smallest group at order four has just one term. The proof treats its forced value explicitly.

## Order of choices

The labels $`W`$ consist of auxiliary elements $`U`$, groups $`P`$ of class $`c`$, and a final finite set $`Z`$ above $`n`$. Put $`F=O\cup U`$ and $`F'=F\setminus\{b\}`$. All cardinality bounds in this proof can be fixed from $`h,Q,|O|`$ before choosing any labels.

* Use at most $`2Q+2|O|`$ auxiliary elements.
* For $`P`$ use at most $`|O||F|^2`$ groups of at most $`w-1`$ labels.
* For $`Z`$ use two labels and at most $`(h+1)2^{|O|+2}`$ groups of at most $`h+2`$ labels.
* The forbidden-sum list for [thinning](thinning.md) has at most $`\sum_{j=1}^w |F|^{w+2-j}`$ entries.

Take $`K`$ large enough to bound both $`|O\cup W|`$ and the list length. Choose $`L\ge\max(M,N,2\max O)`$ and $`J\gt L`$ by the thinning lemma. We first enforce Sidon uniqueness only with $`R_J=R\cap[1,J]`$. This permits us to fix the labels at scales far beyond $`J`$. The thinning lemma will handle the rest of $`R`$.

## Auxiliary elements

Put $`r_0=2c-b`$. Use only classes outside $`\{b,c,r_0\}`$ for $`U`$. These three need not be distinct. More than half of all classes remain, so every residue is a sum of two allowed ones.

Take two **common** auxiliary elements in each allowed class. For every $`y\in O\setminus\{b\}`$ in class $`r_0`$ take two additional elements $`u_y,v_y`$ reserved just for $`y`$, with $`u_y+v_y\equiv b+c`$. Give all the auxiliary elements different labels, even when the classes coincide.

Choose their values in $`[X,2X]`$ for sufficiently large $`X\gt J`$. Require distinct values outside $`O\cup R`$ and the following independence condition.

> In any equality of sums of at most ten terms per side from $`O\cup U\cup(R\cap[1,20X])`$ with at most two occurrences from $`R`$ in total, each member of $`U`$ occurs equally often on the two sides.

Also require $`F\cup R_J`$ to be Sidon. To obtain this, sample independently in the prescribed progressions. Each nontrivial net coefficient on a label makes the probability of an equality at most $`O(1/X)`$ for fixed other entries. There are boundedly many position and multiplicity patterns. For each pattern in the independence test the entries of $`R`$ give $`O(X^{2\alpha})=o(X)`$ possibilities. The Sidon test with $`O\cup R_J`$ uses only a fixed finite old set, already Sidon. Distinctness and avoidance of $`R`$ cost $`O((1+X^\alpha)/X)`$ per label or comparison. A union bound proves existence. Fix these choices before choosing $`n`$.

## Which sums need repairs?

Take $`n\equiv b+hc`$ sufficiently large compared with all fixed data. In a sum of $`h+1=w+2`$ entries of $`F'\cup T\cup P`$ equal to $`n`$ at least two entries must be in $`F'`$. With none the residue would be $`(w+2)c`$, and with just one that element would be congruent to $`b`$. Neither is possible.

The forbidden values for a full $`w`$-term sum from $`T`$ are therefore

```math
H=\{n-p-q:p,q\in F',\ p+q\equiv b+c\}.
```

To cover a large $`g`$ by $`h`$ summands, the usual choice is $`x\in O`$ congruent to $`g-wc`$, followed by $`w`$ entries of $`T^*`$. If $`g-x\in H`$ the expression to repair is

```math
g=n-p-q+x,\qquad p,q\in F',\qquad p+q\equiv b+c .
```

Prepare for every such triple $`p,q,x`$. For each choose a sum $`Y`$ of distinct entries of $`F`$ and a group size $`k`$. Set

```math
s=p+q-x+Y,\qquad g=Y+(n-s).
```

The group for $`(k,s)`$ will consist of $`k`$ new entries of class $`c`$ summing to $`n-s`$. Equal pairs $`(k,s)`$ receive just one group.

1. If $`x`$ differs from both $`p,q`$, use $`Y=u+v`$ with distinct common auxiliaries satisfying $`u+v\equiv g-(w-1)c`$, and $`k=w-1`$.
2. If $`x`$ cancels against one of $`p,q`$, let $`y`$ be the remaining term. When $`y\not\equiv r_0`$ use $`Y=b+u`$ with a common auxiliary $`u\equiv2c-y`$, and $`k=w-1`$. This residue is allowed. Indeed $`y\not\equiv b`$ since $`y\in F'`$, and $`y\equiv c`$ would force the canceled $`x`$ in $`F'`$ to be congruent to $`b`$.
3. In the cancellation case with $`y\equiv r_0`$ we have $`y\in O\setminus\{b\}`$ since $`U`$ avoids that class. Take $`Y=b+u_y+v_y`$ and $`k=w-2`$.

In all cases $`n-s\equiv kc`$ and the number of entries including the group is $`h`$. These choices only depend on the residue of $`n`$.

**A whole group cannot complete a forbidden representation.** There is no sum $`D`$ of $`w+2-k`$ entries of $`F'\cup T`$ equal to $`s`$. Such a sum would use at least two entries of $`F'`$ by the residue calculation, and hence at most two of $`T`$. They are at most $`s\le8X`$ by nonnegativity. Apply auxiliary independence.

* In case 1, $`x+D=p+q+u+v`$. Since $`x\in O`$, the terms $`u,v`$ must occur in $`D`$. The remaining term $`d`$ would satisfy $`x+d=p+q`$. Every auxiliary on the two sides cancels by independence. What remains is an equality of sums of at most two terms in $`O\cup R`$ with $`x`$ on the left and neither right-hand term equal to $`x`$. This is impossible by the Sidon condition.
* In cases 2 and 3 the chosen auxiliaries must occur in $`D`$. The two leftover terms would sum to $`b+y`$ without $`b`$. Cancel any matching auxiliary terms by independence. The resulting equal-length sums of at most two terms in $`O\cup R`$ must coincide as multisets by the Sidon condition, which is impossible since $`b`$ occurs on only one side.

## Choosing the group entries

For $`k\ge2`$ choose the first $`k-1`$ labeled entries independently and uniformly among integers in class $`c`$ within $`n/(4k^2)`$ of $`n/k`$, and fix the last by the required sum. Use independent choices for different groups. For $`k=1`$ the only entry is $`n-s`$. For sufficiently large $`n`$ all entries exceed $`n/(2w)`$ and are at most $`n`$. An expression in the labels is constant in the free choices exactly when its coefficients are constant throughout each group.

A nonconstant expression hits any specified set of $`o(n)`$ possible values with probability $`o(1)`$ by conditioning on all but one free choice with nonzero net coefficient. The number of patterns is bounded. This handles the following tests whenever the expressions are nonconstant.

* Avoid equal labels and avoid membership in $`F\cup R`$, using the size bound on $`R`$.
* Avoid a nontrivial pair collision with entries in $`F\cup P\cup R_J`$. The old entries in this test range over a fixed finite set.
* Avoid a sum $`n`$ from $`w+2`$ terms of $`F'\cup T\cup P`$ involving a label. At most $`w`$ terms are in $`T\cup P`$, so at most $`w-1`$ are in $`T`$. The entries are nonnegative and at most $`n`$. There are $`O(n^{(w-1)\alpha})=o(n)`$ possible subtotals from $`T`$.

For the forbidden-sum test, a constant pattern using labels contains a whole group. The remainder is $`s`$, too small for any additional label, and was just ruled out. For the Sidon test we cancel common terms first. A constant comparison involving a remaining label must use one or more whole groups on the two sides.

If $`w\ge4`$, the only whole group that can fit on one side has size two. It cannot equal an old pair for large $`n`$, and two such groups with the same sum have already been identified. This settles all constant patterns for $`w\ge4`$.

## The extra check for $`w=3`$

The singletons are precisely the case 3 entries

```math
l_y=n-s_y,\qquad s_y=b+y+u_y+v_y.
```

They are distinct by the independence of the reserved auxiliaries and lie above all fixed entries. Exclude choices of $`n`$ with any $`l_y\in R`$. Up to $`B_0`$ this costs $`O((1+B_0)^\alpha)`$ values of $`n`$ since the list of shifts is fixed. Arbitrarily large $`n`$ remain in the prescribed progression.

Each side of a constant pair comparison now has the form of an old pair, a whole two-entry group, one singleton plus an old term, or two singletons. Here old means in $`F\cup R_J`$. Terms of order $`n`$ separate these forms into three levels with leading coefficients zero, one and two. Only equal levels can collide for large $`n`$.

* At level two the equality becomes $`s_y+s_{y'}=s_z+s_{z'}`$. The reserved auxiliaries determine the multiset of the two indices, even for doubles.
* At level one a comparison $`l_y+d=l_z+e`$ gives $`s_z+d=s_y+e`$. If $`y\ne z`$ each index has **two** reserved auxiliaries that are absent from the other shift. One old term per side cannot balance them. If $`y=z`$ the comparison is trivial.
* Two whole pairs with the same sum were identified. Comparing a case 1 or 2 pair of sum $`n-s`$ with $`l_y+d`$ gives $`s_y=s+d`$. On the right at least one **common** auxiliary occurs positively in $`s`$. The only possible minus sign in $`s`$ is on $`x\in O`$. On the left there are only reserved auxiliaries and members of $`O`$. This violates independence.

These tests use at most eight entries on either side and at most two from $`R_J`$. Level zero is already Sidon. Hence for all sufficiently large eligible $`n`$ a successful choice of $`P`$ exists.

## A fixed shift for finite deletions

Choose two new distinct integers $`a_1,a_2`$ above $`10(h+2)n`$. For every nonempty $`I\subseteq O\cup\{a_1,a_2\}`$ with $`j=|I|\le h`$ prepare $`h+1`$ pairwise disjoint groups of $`j+2`$ entries, each with sum

```math
a_1+a_2+\sum_{x\in I}x .
```

All the new entries, including $`a_1,a_2`$, form $`Z`$. Choose them distinct, outside $`F\cup P\cup R`$ and above $`n`$, so that $`F\cup P\cup Z\cup R_J`$ is Sidon.

To do so, first choose $`a_1,a_2`$ successively, avoiding $`R`$ and the finitely many values making a collision with $`F\cup P\cup R_J`$ and the previously chosen entry. They may be arbitrarily large. Put $`V=a_1+a_2`$. For each group with sum $`s`$ and size $`k`$ choose $`k-1`$ independent integers uniformly within $`V/(4k^2)`$ of $`s/k`$ and fix the last by the sum. We have $`V\le s\le 2V+h\max O`$. Each label exceeds $`n`$ and is $`O_h(V)`$. An equality of labels or a nontrivial pair collision involving a label after cancellation is nonconstant in the free variables. A nonzero uniform coefficient throughout any group would require at least three slots on one side. Membership in $`R`$ costs $`O(V^{\alpha-1})`$ per label. All other tests against the finite set of older entries cost $`O(1/V)`$ per pattern. Taking $`V`$ large proves existence.

## Applying the thinning lemma

Use $`D=F\cup P\cup Z`$. Forbid every sum of $`j`$ terms of $`T`$ equal to $`n`$ minus a sum of $`w+2-j`$ terms of $`F'`$, for $`1\le j\le w`$. The latter sums are bounded before choosing $`n`$, so the forbidden targets exceed $`wJ`$. For $`j=w`$ omit targets outside class $`wc`$ as impossible. The resulting full-length list is exactly $`H`$.

The [thinning lemma](thinning.md) gives $`R^*`$ with the required properties. Set $`W=U\cup P\cup Z`$. No representation of $`n`$ avoiding $`b`$ uses $`Z`$, whose entries exceed $`n`$. One involving $`P`$ was ruled out in the group tests. The remaining ones would need only $`F'`$, which is too small in value, or a sum on the forbidden list.

All representations from the hypothesis of integers between $`N`$ and $`L`$ remain available because the entries are nonnegative. For $`g\gt L`$ choose $`x\in O`$ congruent to $`g-wc`$. Then $`z=g-x\gt L/2`$. If $`z\notin H`$, use $`x`$ and $`w`$ distinct terms of $`T^*`$. If $`z\in H`$, use the three-case repair with its prescribed group. In each case the $`h`$ entries are distinct. This proves the stage assertions.

[Iteration and the use of the shift](construction.md) · [Theorem](README.md)
