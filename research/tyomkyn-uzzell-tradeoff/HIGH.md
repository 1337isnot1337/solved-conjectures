# A second term for the twin count from four parts onward

Use [the definitions and conditional profile bounds](CORE.md). Let $`r\ge4`$ and put

```math
 d=r-1,\qquad L=\log_d n,\qquad \alpha=c\log_2 d .
```

We treat $`0\lt\alpha\le1`$, so the allowed deficit is $`\alpha nL`$. Write $`k=\lceil r\alpha\rceil`$ and define

```math
 J_n=L\left(\frac{T_r(n,c)}n-1+\alpha\right),\qquad
 C=\frac{kd}{r}-\alpha+\alpha\log_d(\alpha/k).
```

**Theorem.** The correction to the leading twin count satisfies

```math
              0\lt C=\liminf_{n\to\infty}J_n
                \lt\limsup_{n\to\infty}J_n\le C+\alpha .       \tag{1}
```

In particular the threshold coefficient in [Problem 5.1](https://github.com/1337isnot1337/solved-conjectures/blob/f88295be75745c75d8817dff9e40e5f7991a7632/research/tyomkyn-uzzell-twins/PROOF.md) forces twins even **at equality**. At $`c=1/\log_2 d`$ the minimum is of order $`n/\log n`$ and the lower limit of $`T_r(n,c)L/n`$ is $`r-2-\log_d r`$. The coefficient of this scale cannot be a single constant valid up to a vanishing error for all orders.

We first prove the lower estimates. The [examples](EXAMPLES.md) prove the upper estimates and sharpness of the lower limit.

## 1. Bounded exceptions

Consider any sequence of graphs for which $`D\le\alpha n L`$ and $`L(\alpha-s/n)`$ is bounded above. These include any sequence needed to disprove the lower bound in (1). We pass to subsequences when necessary. The cost in [the core estimate](CORE.md) satisfies

```math
 \sum_i H_d(P_i)\ \le\ \sum_z L_z
       \ \le\ r\alpha L+o(1),\qquad
 \sum_i H_d(P_i)\ \ge\ \sum_i a_i\log_d u_i
       \ =\ r\alpha L-O_r(1).                                \tag{2}
```

Here the second lower bound counts the atoms of mass $`1/u_i`$ from single vertices. In particular $`s/n=\alpha+O_r(1/L)`$.

We need the following strict form of the [cover lemma](https://github.com/1337isnot1337/solved-conjectures/blob/f88295be75745c75d8817dff9e40e5f7991a7632/research/tyomkyn-uzzell-twins/COVERS.md) for $`q=1/d`$. For each part choose a minimum cover of the forbidden pairs, and write $`p_*`$ for the sum of their sizes. There is $`\rho=\rho_r\lt1`$ such that

```math
                q^B\prod_i W(\mathcal H_i;q)\le\rho^{B+p_*}.   \tag{3}
```

To see this, in the initial pair branching of that proof every leaf at depth $`p`$ has $`p\ge p_*`$. For $`r\ge5`$ its contribution to the left side is at most

```math
     (qA)^B(2qA)^p 2^{-p},\qquad A=(1+q)^{r-2},
```

with $`2qA\lt1`$ by Section 4 of the lemma. For $`r=4`$ take $`t=61/50`$, $`u=\sqrt t`$ in Sections 5–6 instead. The same bound holds with $`A=t^2`$. In fact $`2qt\lt1`$, $`3q=1`$ and

```math
    t^3\gt(4/3)^2,\qquad q/t+1/t^2\lt1,\qquad
    q+\max\{1/t,q+4/9\}\lt t,\qquad 2qt^2\lt1 .
```

These are all the needed comparisons. In either case take $`\rho=2qA`$ and sum using $`\sum 2^{-p}=1`$ over leaves.

Apply (3) and the entropy inequality to the full core parts with $`E=\varnothing`$. By (2), $`B+p_*=O_r(1)`$. Put into $`E`$ every vertex with $`b_z>0`$ and the vertices of the chosen pair covers. Then $`|E|=O_r(1)`$. Label each remaining outside vertex $`y\in Y=Z\setminus E`$ by the unique part where it is unavailable. Adjacent vertices in $`Y`$ cannot have the same label. Such a pair would be available together in $`r-1`$ parts but seen in at most $`r-2`$ of them, giving a forbidden pair missed by a chosen cover.

## 2. A necessary vertex in every class with many singles

After passing to a subsequence we may number the bounded set $`E`$ consistently. Partition each core part by the neighborhood in $`E`$ and then by whether the vertex is single. There are a bounded number of possible classes. Assume their relative sizes in each part converge. Call a class positive when its limiting relative size is positive. Write $`x_i=\lim a_i`$, so $`\sum_i x_i=r\alpha`$.

For a class in part $`i`$, use [the conditional cover argument](CORE.md). Every clique in the union of its remaining profiles has size at most $`d`$, by the labels. Keep every minimal unseen clique of size at most $`d-1`$. Keep a minimal unseen clique of size $`d`$ only when it occurs as the set $`Q`$ obtained from some actual saturation witness in the claim of that argument. The resulting family $`\mathcal F`$ still certifies every miss. A witness with a smaller unseen subset can be shrunk to such a retained subset. Otherwise the whole witness set is retained.

**Cost in a positive class.** In a part and class let $`D_i`$ be the mean size of the missed set on the union of that class's $`Y`$-profiles. Then

```math
                       D_i\ge H_d(P'_i).
```

Indeed branching on an edge of size at most $`d`$ costs at most one at weight $`1/d`$. Thus $`W(\mathcal F;1/d)\le1`$ and the entropy inequality applies. The mean over classes, summed over parts, of these nonnegative differences is bounded. The sum of the mean $`D_i`$ is at most $`\sum_z L_z`$, by nonnegativity of the conditional unavailability costs. The mean entropy loses at most a constant from (2), since the class variable has bounded support and the omitted coordinates are fixed in each class. Consequently

```math
                    D_i-H_d(P'_i)=O(1)
```

in every positive class. A positive class of singles has entropy $`L+O(1)`$. In a positive class of vertices with twins the entropy is $`O(1)`$. Indeed the single classes alone already contribute $`\sum_i a_i\log_d u_i-O(1)`$ in mean, using boundedness of $`-x\log_d x`$ and the bounded number of classes.

**Small cliques and full cliques.** For every positive class, the cover number of its retained edges of size at most $`d-1`$ is bounded. Branch on those edges first. If their cover number is $`h`$ this gives $`W(\mathcal F;1/d)\le(1-1/d)^h`$. Each branch needs at least $`h`$ choices to hit them, and subsequent edges cost at most one. This proves the bound using the entropy inequality. Fix one such bounded cover per positive class and let $`K`$ be their union.

Enlarge $`K`$ by every vertex $`y\in Y`$ unavailable in a positive class whose part is different from the label of $`y`$. This adds only boundedly many vertices. Indeed the mean of the conditional cost $`B`$ is bounded by (2) and the preceding bound on the mean entropy loss. Every such unavailability contributes to $`B`$ in addition to the label already missing, with probability bounded below. We use this enlarged $`K`$ throughout.

For every positive class of singles the cover number of its retained full edges tends to infinity. If it were bounded along a subsequence, test a bounded cover of those edges first, taking or omitting each vertex. At weight $`1/(d-1)`$ this costs a bounded factor and leaves rank at most $`d-1`$. The entropy inequality gives $`D_i\ge\log_{d-1}n-O(1)`$, contradicting $`D_i=L+O(1)`$. Deleting the full edges that meet $`K`$ still leaves an unbounded cover number tending to infinity, since $`K`$ is bounded.

**The pivot.** Fix a positive class of singles in part $`i`$ and one retained full edge $`Q`$ avoiding $`K`$. Its $`d`$ vertices carry all the labels other than $`i`$. By retention, $`Q`$ consists of one miss and $`d-1`$ members of the common clique witnessing that miss. The one further member of that witness is outside $`Y`$ and adjacent to all of $`Q`$. It cannot be a core vertex. It would have to lie in a different part from $`i`$, where the namesake label is unavailable. It is therefore a vertex $`z\in E`$, seen by every vertex of the class. Call it a pivot for $`Q`$.

No positive class in another part $`j`$ sees this pivot. Otherwise let $`Q'`$ be $`Q`$ without its label $`j`$. Our class in part $`i`$ sees $`Q'`$ by minimality. If the class in part $`j`$ sees $`Q'`$, then two core vertices, the pivot and $`Q'`$ give a forbidden clique. Every member of $`Q'`$ is available in the class in part $`j`$ by the enlargement of $`K`$. Thus $`Q'`$ contains a minimal unseen clique there of size at most $`d-1`$, contradicting $`Q\cap K=\varnothing`$.

For each positive class of singles choose one pivot that serves a family of these full edges with cover number tending to infinity. Such a choice exists because the sum of the cover numbers over the boundedly many possible pivots is at least the cover number of all the full edges avoiding $`K`$. Pass to a subsequence to fix these choices. No positive class of vertices with twins in part $`i`$ can see a chosen pivot either. Its profiles would have to miss a vertex in each such full edge, since seeing the whole edge and pivot is impossible. These vertices are all available there by the enlargement of $`K`$, contradicting $`D_i=O(1)`$ for that class.

## 3. Paying for the pivots

Write $`F_i`$ for the set of distinct pivots chosen in part $`i`$, $`h_i=|F_i|`$ and $`F=\bigcup_i F_i`$. The sets $`F_i`$ are disjoint. We have $`h_i>0`$ exactly when $`x_i>0`$. Each chosen pivot has total probability of being seen, summed over parts, at most $`x_i+o(1)`$. Thus

```math
                 \sum_{z\in F}L_z\ge \sum_i h_i(d-x_i)-o(1).
```

Now condition **only on** the profile on $`F`$ and on whether a vertex is single, averaging (3) of [the conditional bound](CORE.md) for $`Y=Z\setminus F`$. This time all the other vertices of $`E`$ are variables again. Within the single vertices of a part with $`x_i>0`$, all but a vanishing fraction see a nonempty subset of $`F_i`$ and no other chosen pivot. Hence conditioning on the pivot coordinates loses at most $`\log_d(2^{h_i}-1)+o(1)`$ entropy among those singles, by continuity on a fixed finite alphabet. When $`x_i=0`$ the loss weighted by $`a_i`$ is $`o(1)`$. Discarding the entropy from vertices with twins gives

```math
 \sum_{z\in Z\setminus F}L_z
 \ge\sum_i a_i\log_d(a_i u_i)
       -\sum_{i:x_i>0}x_i\log_d(2^{h_i}-1)-o(1).
```

A zero coefficient times a logarithm of zero is interpreted as zero. For $`h\ge1`$ and $`0\le x\le1`$,

```math
           h(d-x)-x\log_d(2^h-1)\ge d-x,
```

strictly if $`h\ge2`$, since $`(h-1)(d-1)\ge h>h\log_d2`$ in that case. Combining the estimates gives

```math
 \frac{rD}{n}\ge\frac{rs}{n}L+
     \sum_{i:x_i>0}\left(d-x_i+x_i\log_d(x_i/r)\right)-o(1).
                                                               \tag{4}
```

Let $`j`$ be the number of positive $`x_i`$. Since $`0\le x_i\le1`$ and $`\sum_i x_i=r\alpha`$, we have $`j\ge k`$. By strict convexity, the sum in (4) divided by $`r`$ is at least

```math
                    jd/r-\alpha+\alpha\log_d(\alpha/j).
```

This increases strictly with real $`j\ge r\alpha`$ because $`d>1/\ln d`$. Equality at $`C`$ therefore requires $`j=k`$ and every positive $`x_i=r\alpha/k`$. The cost is positive since $`d-x+x\log_d(x/r)`$ decreases on $`0<x\le1`$ and its value at one is $`r-2-\log_d r>0`$. This proves the lower bound in (1).

## 4. Why the correction must fluctuate

Suppose a sequence attains $`J_n\to C`$. Take minimizing graphs and subsequences as above. All inequalities leading to (4) must have vanishing slack. Each active part has just one chosen pivot, $`j=k`$ and $`x_i=r\alpha/k`$ there.

In the final conditioning on $`F`$ and single status, choose in every active part the class of singles seeing its own pivot alone among $`F`$. Its size is

```math
                       m_i=(\alpha/k+o(1))n.
```

In the other parts choose any class of positive limiting mass. The probability of the resulting tuple stays bounded away from zero. Thus (3) of [the conditional bound](CORE.md) has vanishing slack on that tuple. By the strict estimate (3) above, $`B=p_*=0`$ for the tuple eventually, since the two are integers. As in Section 1, labels now rule out edges of size above $`d`$ in every part. So each weight sum is at most one. In particular, for the $`m_i`$ distinct profiles of an active class, their integer miss counts $`\ell_v`$ satisfy

```math
       \sum_{v}d^{-\ell_v}\le1,\qquad
       \frac1{m_i}\sum_v\ell_v=\log_d m_i+o(1).
```

The second assertion follows because each individual entropy slack is nonnegative and their sum tends to zero. It follows that $`\log_d m_i`$ has distance tending to zero from an integer. Indeed for $`X=\ell_v-\log_d m_i`$ under the uniform distribution we have $`\mathbb E d^{-X}\le1`$ and $`\mathbb E X=o(1)`$. The continuous function $`d^{-x}-1+x\ln d`$ is nonnegative and bounded away from zero off every neighborhood of zero. Its expectation tends to zero.

Take instead $`n`$ the nearest integer to $`(k/\alpha)d^{m+1/2}`$ with $`m`$ tending to infinity. Then $`\log_d((\alpha/k)n)`$ stays away from integers. No subsequence along these orders can attain $`C`$. With the bounded upper estimates from [the constructions](EXAMPLES.md), this proves the strict gap in (1).
