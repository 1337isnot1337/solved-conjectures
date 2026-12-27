# The positions of the most likely labels in Letac’s dice problem

OpenAI Codex and Cinna Davis, 27 December 2026.

Suppose two independent, finitely supported integer dice give a sum uniform on its support. On the first die suppose exactly one label has probability below the maximum. All the other labels, called **units**, have the same probability. Translate the least labels to zero and write $`U`$ for the set of units on the first die.

**Theorem.** There are $`h\ge2`$, integers $`q_i\ge2`$ and positive integer steps $`D_i`$ such that

```math
 U=\left\{\sum_{i=1}^h e_i D_i:0\le e_i\lt q_i,\ e_i\in\mathbb Z\right\},
 \qquad D_{i+1}>q_iD_i\quad(1\le i\lt h).
 \tag{1}
```

The digits are unique. The number of distinct consecutive gaps is $`h`$. In particular $`|U|=\prod_i q_i`$ is composite and the polynomial of the units is a product of geometric sums. All of its complex zeros lie on the unit circle.

The theorem is a necessary condition in the one-lighter-label case of [Green’s Problem 28](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=16). We place no restriction on the probabilities of the second die or the number of representations of a sum. The full problem and the remaining positions in (1) are open here.

For example, consider unit pairs of the form $`\{z,z+10\}`$ where $`z`$ runs through $`0,44,101,158,202`$. All the runs at spacing ten have the same size. But the gaps between these pairs are $`34,47,47,34`$. Joining at gap $`34`$ gives two pairs, then a single pair, then two pairs. We show that these three groups must all have the same size. This excludes every position of the lighter label for this example.

## 1. The unit matrix

Divide the probabilities of each die by its maximum. The least sum has one representation and a pair of maxima supplies weight one, so the common weight of an attainable sum equals one. In particular both endpoints on each die are units. Put $`m=\max U`$. Reflect both dice if needed so the lighter label $`s`$ has $`s\ge m/2`$. Denote its weight by $`a\in(0,1)`$ and the weights on the other die by $`b_j`$, zero off its support. Then

```math
 c_j=\sum_{u\in U}b_{j-u}+a b_{j-s}\in\{0,1\}.
 \tag{2}
```

We use [twinheterodox, *One lighter label in Letac’s dice problem*, Theorems 1–3](https://hexagonmath.org/pdf/2612.03716v1). The units are symmetric about $`m/2`$, with at least two units on either side of $`s`$. They are not in arithmetic progression, and $`a`$ has algebraic degree at least five. We need only that the degree exceeds two.

Here is the unit matrix argument of [Lemma 6 in the same paper](https://hexagonmath.org/pdf/2612.03716v1#page=5), in our orientation. The weights $`b_j`$ for $`j<s`$ are binary by induction in (2). At $`s`$ the contribution $`a b_0=a`$ forces all contributions from positive units to vanish, leaving $`b_s=1-a`$. For $`u>0`$ in $`U`$ we have $`b_u=0`$, since the total $`u`$ already receives one from $`b_0`$.

Consider the matrix $`b_{s+u-v}`$ with rows and columns indexed by units in increasing order. Its diagonal is $`1-a`$. Above the diagonal all entries are binary and hence vanish. After removing the diagonal the row sums are zero followed by copies of $`a`$, by (2). The column sums are in reverse order by symmetry of $`U`$. The second row fills the first column, then the third fills the second, and so on. For units $`u>v`$ we obtain

```math
 b_{s+u-v}=
 \begin{cases}
 a & \text{if the units are consecutive},
 \\ 0 & \text{otherwise}.
 \end{cases}
 \tag{3}
```

## 2. Joining copies of the same set

Start with the partition of $`U`$ into singletons. At an intermediate step we have a partition into translated copies of one finite set $`P`$ with least element zero, greatest element $`d`$ and $`d-P=P`$. The copies occupy disjoint successive intervals. If there is more than one copy, let $`g`$ be the smallest gap between the end of a copy and the start of the next. Join copies across every such gap $`g`$, forming groups. Inside a group the starts of the copies form a progression of step $`D=d+g`$.

**Claim.** Every group has the same number of copies, at least two.

By (3), $`b_{s+g}=a`$. Another consequence of a gap $`g`$ between two copies is

```math
 b_{g+u}=0\quad (u\in P),\qquad
 b_{s+g+u}=0\quad (u\in P,\ u>0).
 \tag{4}
```

Indeed $`g+u`$ is the distance from the end of the earlier copy to a unit in the later copy. A positive unit difference cannot carry positive partner weight because the larger unit is already full from $`b_0`$. For $`u>0`$ the distance is nonconsecutive, so (3) applies.

Consider the matrix $`M=(b_{s+g+u-v})_{u,v\in U}`$. Each row has the positive diagonal entry $`a`$, so its row sum equals $`1-a b_{g+u}`$ by (2). Any entry with $`v-u>g`$ is binary and therefore zero.

Look first at the square submatrix on the initial copy $`P`$. Its final row has only its diagonal $`a`$ within this copy, by symmetry of $`P`$ and (4). The full row sum is one by (4). Thus the first gap to the next copy must be $`g`$, since a larger gap would leave no other contribution. Each earlier row of the initial copy has sum one within the copy, as (4) gives full row sum one and every later copy is more than $`g`$ away. These statements also hold for a singleton $`P`$, where there are no earlier rows.

All square submatrices on individual copies are identical. Mark every entry within one copy and the entry from each copy end to the next start at distance $`g`$. The latter is $`b_s=1-a`$. The marked entries sum to one in every row except the ends of groups, where they sum to $`a`$. Consequently every unmarked entry outside those end rows vanishes. Reflection across the other diagonal preserves both the matrix and the marking, so every unmarked entry outside the columns of group starts vanishes as well.

## 3. The remaining matrix

Write the groups in order, with first and last positions $`z_i,w_i`$ and copy counts $`k_i`$ for $`0\le i<\ell`$. Thus $`w_i=z_i+k_iD-g`$. Keep the rows of the group ends and the columns of the group starts, after setting all marked entries to zero. The remaining entries are

```math
 T_{ij}=
 \begin{cases}
 b_{s+g+w_i-z_j} & w_i>z_j,
 \\ 0 & w_i\le z_j.
 \end{cases}
 \tag{5}
```

Indeed a later group is more than $`g`$ away, and equality $`w_i=z_i`$ means the group consists of just one unit. When a group consists of one copy with more than one unit, its entry from end to start was marked but already zero by (4). The preceding saturation leaves the row sums of $`T`$ equal to $`1-a-a b_{g+w_i}`$. Its column sums are in reverse order by symmetry, and each is at most $`1-a`$. Moreover,

```math
 \sum_i b_{g+w_i}\le\sum_{u\in U} b_{g+u}\le c_{m+g}\le1 .
 \tag{6}
```

Suppose the counts $`k_i`$ are not all equal. The first count $`K=k_0`$ is at least two by the first-gap argument. The last is also $`K`$ by reflection, so there are at least three groups. The two outer groups have span $`KD-g`$ and at least two gaps larger than $`g`$ separate them. Hence $`m>2KD`$ and $`KD<s`$. The first row of (5) gives

```math
 T_{00}=b_{s+KD}=1-a-a b_{KD}>0.
 \tag{7}
```

Indeed $`b_{KD}`$ is binary, the entry is nonnegative and $`a\ne1/2`$. If any group were longer than the first, the starts of its copies numbered zero and $`K`$ would be nonconsecutive units at distance $`KD`$, contradicting (3) and (7).

Let $`j`$ be the first index with $`k_j<K`$. Then $`T_{jj}=0`$. This is by definition for a single unit. Otherwise $`k_jD`$ is a nonconsecutive unit difference in the first group. Use the starts of copies numbered $`0`$ and $`k_j`$ from zero, with an intervening unit because the shorter group has at least two units. Now apply (3).

The first $`j+1`$ rows therefore use only the first $`j`$ columns. Equation (6) gives

```math
 (j+1)(1-a)-a\le \sum_{i=0}^j\sum_v T_{iv}\le j(1-a).
```

Thus $`a\ge1/2`$. Equation (7) forces $`b_{KD}=0`$ and $`T_{00}=1-a`$. Every column before $`j`$ is filled by its own diagonal entry $`1-a`$. Row $`j`$ must have sum zero, giving

```math
 a b_{g+w_j}=1-a.
 \tag{8}
```

The reflected group is also shorter and cannot precede this one. Consequently $`z_j\le m-w_j`$ and

```math
 g+w_j\le m/2+(k_jD+g)/2\le m/2+KD/2<2s.
```

By solving (2) successively, all $`b_n`$ with $`0\le n<2s`$ lie in $`\mathbb Z+\mathbb Z a`$, since $`b_{n-s}`$ is binary. Substitution in (8) gives a polynomial of degree at most two with integer coefficients and constant coefficient $`-1`$ vanishing at $`a`$. This contradiction proves the claim.

## 4. Iteration

Replace $`P`$ by the union of $`q`$ translates $`P+jD`$ for $`0\le j<q`$, where $`q`$ is the common group size. This new set is symmetric and has span $`qD-g`$. The next gap $`g'`$, if there is one, exceeds $`g`$. The next step is therefore $`qD-g+g'>qD`$.

Every step joins at least two copies and removes exactly one distinct gap size. The construction stops with one copy, which is $`U`$, and yields (1) with unique digits by disjointness. The one-step case would be an arithmetic progression. Finally each factor $`1+x^{D_i}+\cdots+x^{(q_i-1)D_i}`$ of the unit polynomial has only roots of unity, proving the assertion on zeros.
