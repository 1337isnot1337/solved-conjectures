# Matching within the fibers of a finite quotient

[Character theorem](many.md) · [Sum correction](correction.md) · [Walk](phases.md) · [Audit](many-audit.md)

Use the sum convention for labels as in the [correction lemma](correction.md). A cell is good if its labels sum to zero. Fix a finite abelian group $G$ of order $k$, and a constant $`0\lt\eta\le 1/100`$. Suppose each label occurs $`(1/k+o(1))n`$ times per part and all but $`O(n^{2-2\eta})`$ cells are good.

Use the [random commutator walk](phases.md#a-walk-using-words-of-column-permutations) $T$ on rows with parameters

```math
m=\lceil n^{\eta/8}\log n\rceil,\qquad
\ell=\lceil 10 n^{\eta/16}\log n\rceil .
```

Write the eigenvalues of $T$ in decreasing order with multiplicity, beginning at index one.

**Lemma.** For sufficiently large odd $n$, if

```math
\lambda_{k+1}(T)\le 1-n^{-\eta/16},
```

then the Latin square has a full transversal.

The labels need only be approximately additive. They may be inaccurate on whole lines. We correct the total sum, remove exceptional vertices, then construct switches between vertices of the same label. The reserve will have a separate flexible set for each label. An integer calculation allows these sets to handle arbitrary balanced holes of total label sum zero.

## Preparing the labels

Call a vertex exceptional if it lies on more than $`n^{1-\eta}`$ bad cells. There are $`O(n^{1-\eta})`$ exceptional vertices by the total error bound. For each exceptional vertex, using only cells with the other two vertices nonexceptional, give it a label that makes at least $`(n-O(n^{1-\eta}))/k`$ of them good, by the pigeonhole principle. This preserves the size hypothesis on each class. At every nonexceptional vertex at most $`O(n^{1-\eta})`$ cells are now bad, since a pair from different parts specifies one cell. In particular there are at most $`O(n^{2-\eta})`$ bad cells in all. Write $`\lambda`$ for the revised labels. The walk uses the full square, so its transition matrix has not changed.

Take a matching by the [correction lemma](correction.md) for the revised labels. The remaining sum is zero. Greedily cover all still uncovered exceptional vertices, one by one, using good cells meeting no other exceptional vertex. There are linearly many options at each step and only $`o(n)`$ vertices used. All remaining vertices are nonexceptional. The remaining set is balanced and has sum zero.

## Mixing away from a small set of rows

Let $P$ be the orthogonal projection onto the space of row functions constant on each label class. Use the uniform probability inner product. For any unit vector $f$ in this space,

```math
\langle f,(I-T)f\rangle=O_k(m n^{-\eta}).
```

Indeed every coordinate value of $f$ is bounded by $`\sqrt{2k}`$. From a stationary starting row, each of the $`O(m)`$ listed cells is uniform, by the [walk estimates](phases.md#a-move-gives-two-matchings). If they are all good, the signed label change over each link is the difference of its column labels, and these differences telescope to zero over the move because the two lists use the same multiset of columns. Thus only a bad cell can cause the value of $f$ to change.

Write $Q$ for the projection onto the top $k$ eigenvectors. The variational principle gives $`1-\lambda_k=O_k(mn^{-\eta})`$. The assumed gap after index $k$ gives, for each unit $f$ in the range of $P$,

```math
\|(I-Q)f\|^2=O_k(m n^{-\eta+\eta/16})=o(1).
```

Choose orthonormal functions $`e_a`$ given by the normalized indicators of the label classes. Projecting these into the range of $Q$ and applying Gram–Schmidt gives an orthonormal basis $`h_a`$ there with $`\|h_a-e_a\|=o(1)`$, since $k$ is fixed. Consequently on a set $U$ of all but $`o(n)`$ rows all these coordinate differences are uniformly $`o(1)`$, by Markov's inequality with a slowly vanishing threshold.

On the range of $Q$, the operator $`T^\ell`$ differs from the identity by $`O_k(\ell m n^{-\eta})=o(1)`$ in operator norm. Its entries on $U$ from this subspace are therefore

```math
\frac{1}{n}\left(\sum_a e_a(x)\overline{e_a(y)}+o(1)\right)
=\frac{k\,1_{\lambda(x)=\lambda(y)}+o(1)}{n}
\qquad (x,y\in U).
```

Indeed the evaluation vectors $`(h_a(x))_a`$ are uniformly bounded there, and the factor $`1/n`$ converts the uniform inner product kernel to matrix entries. On the orthogonal complement the operator norm is at most $`n^{-10}`$ by laziness and the spectral hypothesis. Hence for $`x,y\in U`$ the transition probability in $`\ell`$ steps is at most $`2k/n`$, and is at least $`k/(2n)`$ for equal labels.

## Switches preserving the label

Put $`d=\lfloor n^{1-\eta/2}\rfloor`$. We claim that for any two distinct nonexceptional vertices of the same part and same label there is a switch of size $`O(m\ell)`$ avoiding any set of at most $`10d`$ additional vertices. Its two matching options use only good cells. A switch is an auxiliary set that can be perfectly matched together with either requested vertex. We may include all previously covered and exceptional vertices in the avoided set.

Start with requests in the column or symbol part. Follow the [correlated-endpoint argument](mixing.md#joining-correlated-endpoints-without-collisions). Choose the common vertex $b$ of the other part uniformly. The two resulting distinct rows $x,y$ are marginally uniform. With probability $`1-o(1)`$ the two initial cells are good by nonexceptionality, $b$ is nonexceptional and available, and $`x,y\in U`$. The good cells imply equal row labels. We bound all costs without renormalizing this choice.

For such a choice take the walk from $x$ conditioned to end at $y$ in $`4\ell`$ steps **and** to be in $U$ at times $`\ell,2\ell,3\ell`$. This conditioning event has probability at least $`c_k/n`$ for some positive constant $`c_k`$. Indeed for the lower bound we may restrict all three intermediate states to the common label, giving at least $`(n/(2k))^3`$ choices with all four transition probabilities at least $`k/(2n)`$.

The three probability comparisons in the shorter walk now have a bound depending only on $k$. For a prefix of length $`3\ell`$ the last transition of length $`\ell`$ has weight at most $`2k/n`$ whenever the checkpoints are respected. Reverse for the suffix. For the two end intervals of length $`\ell`$ the intermediate transition through $U$ at time $`2\ell`$ has weight at most $`2k/n`$ by bounding its last factor and summing its first. These estimates use no pointwise bound outside $U$.

Consequently the [longer move estimates](phases.md#the-completion-argument-with-longer-moves) give total additional failure probability

```math
O_k\left(m\ell(d/n+n^{-\eta})+(m\ell)^2/n\right)=o(1).
```

In detail, state and auxiliary hits on the avoided set cost $`O_k(d/n)`$ per position using the uniform marginal starting row in the unconditioned comparison. Each listed cell costs $`O_k(n^{-\eta})`$ by the global bad fraction under that same stationary law. The hit on $b$ uses uniformity of each auxiliary position from a fixed start. Repeated positions inside a nonreturning move cost $`O_k(m^2/n)`$ per move, and comparisons between moves cost $`O_k(1/n)`$ per relevant pair. These charges apply before discarding return moves and erasing state loops. The terminal switch uses the original two good cells as before.

For two requested rows of equal label choose a nonexceptional column giving two good cells, two nonexceptional symbols and no vertex in the avoided set except possibly the requests. Only $`o(n)`$ choices fail by nonexceptionality and the Latin property. The symbols have equal label. Use the preceding switch on them avoiding also the chosen column and both rows. This proves the claim, since three extra exclusions leave the estimates unchanged.

## Reserve and almost perfect matching

Write $`M=\lfloor n^{21/25}\rfloor`$, $`t=\lfloor n^{2/3}\log^6 n\rfloor`$. Thus

```math
M m\ell=o(d),\qquad t=o(M^2/n),\qquad t=o(M).
```

Use the remaining vertices after preparation. Select a flexible set of $M$ vertices **per label in each part**. Require that every remaining vertex have at least $`M^2/(20kn)`$ good cells into the flexible sets of any prescribed two compatible labels. Compatibility means that the three labels sum to zero. Indeed a fixed vertex has at least $`n/(2k)`$ such choices before sampling by the class sizes, the local bad bound and the small deletion. The pairs are disjoint. Sampling with probability $`M/(2n)`$, applying Chernoff bounds and enlarging the sets gives the requirement simultaneously. We will spend exactly $`s=kBt`$ flexible vertices per label per part for a positive integer constant $B$ specified below.

For each class use the [single-vertex template](mixing.md#from-switches-to-a-transversal) with $`h=M-s`$. As $`h\le M\le 2h`$, first delete the $`2h-M`$ excess optional positions and their incident edges. Reserve exactly the $M$ flexible vertices and $`2h`$ additional compulsory vertices in their class, all disjoint. After spending $s$ there are precisely $`2h+M-s=3h`$ right vertices to match, and the original template works for any such choice. For each list of at most 100 neighbors, use a fresh nonexceptional common vertex producing good cells and fresh nonexceptional third vertices. All these third vertices have the same label because the neighbor list does. Use the switches just proved to connect consecutive third vertices. The construction excludes $`O_k(Mm\ell+n^{1-\eta})=o(d)`$ vertices throughout. A common vertex always exists by the local bad bounds, uniqueness of pairs and the bounded list size.

Denote this reserve by $R$. It can be covered by good cells after spending any $s$ flexible vertices per label per part. Therefore $R$ is balanced and has sum zero. Indeed the spent set is balanced and has sum zero since $s$ is a multiple of $k$.

On the remaining vertices outside $R$, use only good cells. All degrees are $`n-o(n)`$. The [fractional correction](resilience.md#finding-an-almost-perfect-matching-outside-the-reserve) and the [Molloy–Reed bound used earlier](mixing.md#from-switches-to-a-transversal) give a matching leaving exactly $t$ holes in each part after trimming. These holes have total sum zero.

## Filling the flexible sets

First cover each hole with two fresh flexible vertices using any compatible pair of labels. Each choice has at least $`M^2/(20kn)`$ options originally and at most $`6t`$ blocked. Let $z$ record how many flexible vertices have been used in each of the $`3k`$ classes. It has totals $`2t`$ in each part and zero label sum.

Let $`E_a,F_b,H_c`$ be formal unit vectors for the three kinds of class. The integer span of

```math
E_a+F_b+H_{-a-b}
```

consists of exactly the vectors with equal totals by part and zero label sum in $G$. Necessity is immediate. In the quotient of the free abelian group by this span we have

```math
E_a-E_0=F_a-F_0=H_a-H_0=:D_a,
\qquad D_{a+b}=D_a+D_b.
```

Indeed compare the three placements of $a,0,-a$ with one index fixed, and then use the relation for $`a,b,-a-b`$. Thus the equal totals contribute a multiple of $`E_0+F_0+H_0=0`$, and the remaining contribution is indexed by the total label sum. This proves sufficiency.

Here is an explicit coefficient bound. Write $`J(a,b)=E_a+F_b+H_{-a-b}`$ and now take $`D_a=E_a-E_0`$ in the free group. Then

```math
\begin{aligned}
F_b-F_0-D_b &= J(0,b)-J(b,0),\qquad
H_c-H_0-D_c = J(0,-c)-J(c,-c),
\\ D_a+D_b-D_{a+b} &= J(a,b)-J(a+b,0)-J(0,b)+J(b,0).
\end{aligned}
```

Expand $z$ using $`2t`$ copies of $`J(0,0)`$ and one difference from the zero label per vertex. Converting the $F,H$ differences to $D$ costs at most $`8t`$ signed generators. Combining the $`6t`$ differences $D$ successively into $`D_0=0`$ costs at most $`24t`$ more. Thus every coefficient has absolute value at most $`34t`$. Choose $`B=35`$. Taking $`Bt`$ copies of every compatible label triple gives $s$ occurrences of every class. Subtract the representation of $z$. The result is nonnegative and asks for exactly the additional vertices needed to reach $s$ per class.

Realize each requested triple greedily. For a fresh flexible vertex of its first label there are at least $`M^2/(20kn)`$ compatible options in the other two flexible sets, while at most $`3ks=O_G(t)`$ vertices have been used. This works until every class reaches its quota. Cover what remains of $R$ by the templates. Together with the initial matching this gives a transversal.
