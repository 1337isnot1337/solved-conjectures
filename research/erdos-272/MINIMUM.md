# A sharp bound for nonprogressions with a common pair

Let $`\mathcal C`$ be a nonempty finite family of distinct finite sets of integers. Each is a nonprogression, but every two distinct members meet in an arithmetic progression (AP). Suppose all members contain two fixed points at distance $`g>0`$. Write $`U=\bigcup\mathcal C`$ and $`a=\min_{A\in\mathcal C}|A|`$.

**Theorem.** We have

```math
|\mathcal C|\le |U|-a+1+\epsilon,\qquad
\epsilon=\begin{cases}
1 &\text{if }6\mid g\text{ and the common intersection has size two},
\\ 0 &\text{otherwise}.
\end{cases}\tag{1}
```

We can also set $`\epsilon=0`$ if $`3(a-1)>\max U-\min U`$. The coefficient of $`a`$ and the additive allowance in (1) are sharp.

For the extra unit, take the following five sets. Start each with $`\{0,6\}`$. Adjoin either $`\{3\}`$ or $`\{2,4\}`$, and either $`-6`$ or $`12`$, giving four sets. For the fifth adjoin $`\{2,3,4\}`$. Intersections are the common pair, one of its interior grids or a three-term AP of step six. The union has seven points and the minimum size is four. One may also adjoin as many further sets $`\{0,3,6,z\}`$ with distinct $`z>12`$ as desired. For the zero allowance take all the sets $`\{1,\ldots,a-1\}\cup\{z\}`$ for any number of distinct $`z>a`$ and $`a\ge3`$.

This improves the [minimum-size bound for small spans](CONTACTS.md#1-dependence-on-the-minimum-size) to an arbitrary-span theorem, using the grids of [Wu's common AP core lemma](CORE.md). It is a partial result towards [Yang's conjecture for Erdős 272](https://arxiv.org/pdf/2607.23004#page=2). The proof uses a short finite divisor calculation in [allowance.py](allowance.py).

## 1. Removing private points

Take a common AP $`C=\{0,g,\ldots,kg\}`$ after translation. Use $`k=1`$ for the given pair. When at least three points are common, we can instead take a common AP with $`k\ge2`$, redefining $`g`$ for this proof. Indeed for at least two members the common intersection is itself an AP, as an intersection of APs. The single-member case is immediate.

As long as some point occurs in only one row (member), delete that row. Each deletion costs at least one union point. If all rows go, the last deletion costs at least $`a`$ points, proving (1) with no extra unit. Otherwise we work only with the remaining rows, still of sizes at least $`a`$. Every point in their union occurs at least twice.

Here are the facts about [grids and layers](CORE.md#proof) that we use. For each divisor $`d`$ of $`g`$, the grid of index $`d`$ has step $`g/d`$ across $`[0,kg]`$. Its layer consists of the points $`x`$ there with $`g/\gcd(g,x)=d`$. For $`d>1`$ this layer has $`k\varphi(d)`$ points. A grid is the union of the layers indexed by its divisors.

* The label $`b`$ of a row is the lcm of the indices of the grids it contains. Its trace on $`[0,kg]`$ is a union of grids. Every point in the row is a multiple of $`g/b`$. Indeed a second row through the point supplies an AP intersection through $`C`$ and that point. Its step divides $`g`$ and its grid is present. All prime powers dividing $`b`$ have their grids present too.
* Rows of labels $`b,c`$ meet in an AP of step $`g/\gcd(b,c)`$. This follows from divisibility of their coordinates and the presence of all the common prime-power grids.
* A row is **complete** if it contains the grid of its own label $`b`$. Otherwise it is **incomplete**. Any divisor of $`b`$ with missing grid divides no other row's label, by the intersection formula. In particular an incomplete label divides no other label and occurs once.
* A complete row has an exterior point $`z`$ beyond a gap in its grid, since the row is not an AP. This means that extending the grid to $`z`$ would require an absent point. A second row through $`z`$ cannot have label divisible by $`b`$, since their intersection would fill the gap.

Thus no label divides every label, all labels exceed one and there are two incomparable labels. At least one corresponding grid step is at least three. This gives $`3(a-1)\le\max U-\min U`$, proving the span assertion.

## 2. A reference row

Choose a reference row $`A_0`$ of smallest label $`e`$, with one exception. If the smallest label is three and four occurs, use four. Thus every incomplete row other than $`A_0`$ has label $`b>e`$ since three is a prime power. Complete labels different from $`e`$ satisfy

```math
b>e\quad\text{or}\quad(e,b)=(4,3),
\qquad(e,b)\ne(3,4).
```

We will count **all other rows** using the points of the current union outside $`A_0`$, allowing at most one unpaid row. This gives (1) by $`|A_0|\ge a`$ and the deletion argument.

Call a layer occupied if some row contains its grid. For each occupied $`d\nmid e`$ all $`k\varphi(d)`$ points of the layer are outside $`A_0`$. We first use these points to pay for incomplete rows, then use the remaining capacity together with exterior points to pay for complete rows.

## 3. Incomplete rows

In an incomplete row of label $`b>e`$, take the product $`H`$ of those **full** prime powers $`p^{v_p(b)}`$ for which $`v_p(b)>v_p(e)`$. Here $`v_p`$ is the exponent at $`p`$. This product exceeds one.

### A missing product

If the grid of index $`H`$ is missing, choose an inclusion-minimal selection of these prime powers whose product $`s`$ has missing grid. At least two primes occur. Delete the power of the smallest prime $`p`$ in this selection and assign the row to the remaining product $`d`$. Its layer is occupied and $`d\nmid e`$.

For a fixed $`d`$ the deleted primes are distinct. Otherwise one missing product divides the other and so divides another label. Thus the charge to $`d`$ is at most $`L(d)`$, the number of primes strictly below the smallest prime of $`d`$.

### A present product

If the grid of index $`H`$ is present, assign the row to $`d=H`$. For such a charge we must have $`v_p(d)>v_p(e)`$ for every prime $`p\mid d`$. Under this condition put

```math
f=\prod_{p\mid d}p^{v_p(e)},\quad r=d/f,\quad v=e/f.
```

The label is $`b=dw`$ with $`w\mid v`$. Here $`w>1`$ since otherwise the row would be complete. Also $`b>e`$ means $`r>v/w`$. As the rows assigned to this $`d`$ have incomparable labels, the integers $`t=v/w`$ form a divisibility antichain in

```math
\{t:t\mid v,\quad t\lt v,\quad t\lt r\}.
```

Let $`J(e,d)`$ be the maximum size of such an antichain, using zero when the required valuation condition fails.

There is a saving for $`e\in\{2,3,4\}`$ when its unique prime $`p`$ is smaller than every prime dividing $`d`$. Here $`J(e,d)\le1`$. A present-product charge would have $`b=dw`$ with $`w>1`$ a power of $`p`$ dividing $`e`$. It precludes a missing-product charge to $`d`$ deleting $`p`$ since that missing product would be $`dp^j`$ with $`j>v_p(e)`$, divisible by $`b`$. Thus in this case replace $`J(e,d)`$ by zero in the **combined** bound $`L(d)+J(e,d)`$.

### Remaining capacity

After these charges every occupied $`d\nmid e`$ still has at least

```math
R(e,d)+(k-1)\varphi(d),\qquad
R(e,d)=\varphi(d)-L(d)-J(e,d)
```

points available. In particular $`R(e,d)\ge0`$. Indeed the candidates $`t`$ are coprime to $`r`$ and less than $`r`$, so their number is at most $`\varphi(r)\le\varphi(d)`$. If $`d`$ is even this suffices as $`L(d)=0`$. If $`d`$ is odd, the antichain uses each odd part at most once, and at most $`\varphi(r)/2`$ odd integers below $`r`$ are coprime to it, by pairing $`t`$ with $`r-t`$. Also $`L(d)\le(q-1)/2\le\varphi(d)/2`$ for $`q`$ the least prime of $`d`$.


## 4. Exterior points of complete rows

For each complete row different from $`A_0`$ choose a point $`z`$ beyond a gap as in §1. All rows of label $`e`$ other than $`A_0`$ can be paid for by their own $`z`$. These points are distinct and absent from $`A_0`$ by the intersection formula. They are all multiples of $`g/e`$.

For a complete row of label $`b\ne e`$ let $`p`$ now denote the least prime of $`e`$. Among other rows through $`z`$, choose a partner of label $`c`$ maximizing

```math
(v_p(u),u)\quad\text{in lexicographic order},\qquad u=\gcd(b,c).
```

Thus $`u`$ is a proper divisor of $`b`$, and the grid of step $`g/u`$ extends in this row to $`z`$. At fixed $`u`$ and fixed exterior side, the ratios $`b/u`$ are pairwise coprime. Indeed the nearer of any two selected points lies in both rows by grid extension, including in a tie. A common factor would give the nearer row a partner with gcd a strictly larger multiple of $`u`$, contrary to the choice.

There are two ways of paying outside the core interval.

1. If $`up\mid e`$ and $`up\mid b`$, use $`z`$ itself. This point is a multiple of $`g/e`$ since $`u\mid e`$. It cannot be in any row of label $`e`$, which would offer a partner with a larger first coordinate. These payments are distinct even for different $`u`$. If two such rows shared the chosen point, the one with smaller or equal $`v_p(u)`$ would have a partner increasing that coordinate.
2. For $`u\nmid e`$, on each used side at that $`u`$ take the first exterior point of its grid, at distance $`g/u`$ from the interval. This pays for **one** row on that side. The points are distinct by side and $`u`$ and are not multiples of $`g/e`$. They therefore cannot be in $`A_0`$ or coincide with any preceding payment.

Call $`u`$ **available for** $`b`$ if it is a proper divisor of $`b`$ and rule 1 does not apply. For a finite set $`S`$ of possible complete labels different from $`e`$ define $`M_u(S)`$ to be the maximum size of a pairwise coprime subset of

```math
\{b/u:b\in S,\ u\text{ available for }b\}.
```

In particular once $`S`$ is taken to be the set of actual complete labels other than $`e`$, the number still unpaid after §3 and the exterior payments is at most

```math
2\sum_u\max(0,M_u(S)-\mathbf1_{u\nmid e}).
```

We may spend the remaining layer capacities on this count. Each $`b\in S`$ is an occupied index not dividing $`e`$, including in the exceptional case $`(e,b)=(4,3)`$. The quantity to bound for $`k=1`$ is therefore

```math
V_e(S)=2\sum_u\max(0,M_u(S)-\mathbf1_{u\nmid e})-\sum_{b\in S}R(e,b).
\tag{2}
```

A negative value means there is capacity to spare. We need only a count of union points outside $`A_0`$, so the layer credits in the last step need not belong to a particular row that is still unpaid.

## 5. The finite divisor calculation

We prove that $`V_e(S)\le1`$ and that a positive value requires $`6\mid\mathop{\mathrm{lcm}}(\{e\}\cup S)`$. Since all labels divide $`g`$ this implies the divisibility condition in (1). When $`k\ge2`$ the extra $`(k-1)\varphi(b)`$ available at even one $`b\in S`$ gives the zero allowance. For $`S=\varnothing`$ equation (2) is already zero.

### Large labels

Write $`\tau(b)`$ for the divisor count. Removing $`b`$ from $`S`$ decreases the first sum including its factor two by at most $`2(\tau(b)-1)`$, since the coprime maximum drops by at most one for each proper divisor. For $`b>120`$ we have

```math
R(e,b)\ge2(\tau(b)-1).
\tag{3}
```

Indeed $`e<b`$ and the antichain in §3 is among divisors of $`e`$. Its size is at most $`\lfloor\tau(e)/2\rfloor`$ by grouping divisors by their part prime to any one fixed prime of $`e`$. Each group is a chain of equal length at least two. For $`121\le b<14^4`$ the script checks

```math
\varphi(b)-L(b)-\max_{2\le t\lt b}\lfloor\tau(t)/2\rfloor
\ \ge\ 2(\tau(b)-1)
```

by a sieve. For larger composite $`b`$ use $`L(b)\le\sqrt b`$, $`\tau(t)\le2\sqrt t`$ and $`\varphi(b)\ge b^{3/4}/2\ge7\sqrt b`$. The totient estimate follows by multiplication over prime powers. For primes at least five, $`p-1\ge p^{3/4}`$ and the two smaller primes together cost a factor of at most $`6^{3/4}/2<2`$. For prime $`b\ge14^4`$ use $`L(b)\le (b-1)/2`$ and $`\tau(b)=2`$ directly. This proves (3), so all labels above 120 can be dropped without decreasing (2). In particular we can finish immediately if $`e\ge120`$.

### Small labels

For each $`2\le e<120`$ start with the possible labels $`b\le120`$ from §2. Drop any $`b`$ for which $`R(e,b)`$ is at least twice the number of available $`u`$ satisfying either of the following conditions.

* $`u\mid e`$.
* There exists a still possible $`c`$ with $`u`$ available for $`c`$ and $`\gcd(b,c)=u`$.

Indeed, for $`u\nmid e`$ a drop in the positive part in (2) requires a coprime subset of size at least two using $`b/u`$. The second condition is necessary for this. Thus deleting such a label from any current subset can only increase (2) or keep it unchanged. This also justifies simultaneous deletions by applying them one by one. Repeat until there are no more deletions.

The script checks (2) on all 506 resulting subsets, counting the empty subset at each reference label. The only positive values are one, as follows.

| Reference $`e`$ | Subsets giving one after the deletions |
| --- | --- |
| 2 | $`\{3\}`$ |
| 3 | $`\{6,8\}`$ and $`\{6,10\}`$ |
| 4 | $`\{3\}`$ |
| 5 | $`\{6\}`$ |
| 6 | $`\{7\}`$ and $`\{7,12\}`$ |

In every case the lcm with $`e`$ is a multiple of six. This divisibility persists on restoring deleted labels. The proof is complete.

Run `python3 allowance.py` here with Python 3.10 or newer. For both antichain and coprime maxima the list is in increasing order. The code skips the first entry or takes it and restricts the remainder to compatible entries. The example, 38,295 comparisons in (3) and small-label computation are author checks. No independent review or Lean verification is claimed.

## 6. Consequence for transversals

In an admissible family on $`N`$ points fix a point $`p`$. Let $`\mathcal G`$ be all the members avoiding $`p`$, each of size at least $`a`$ with $`3\le a\le N-1`$. Put $`c`$ equal to the number of nonprogressions in $`\mathcal G`$. On the other $`n=N-1`$ points join $`x,y`$ if $`\{x,y\}`$ meets all of $`\mathcal G`$.

If $`c>2(n-a+2)`$ this graph has no four-cycle. Indeed, each member of $`\mathcal G`$ must contain an opposite pair of that cycle. Each such pair supports at most $`n-a+2`$ nonprogressions by (1). In particular the number of triples containing $`p`$ in the original family is at most

```math
\frac{n}{4}\left(1+\sqrt{4n-3}\right)
```

under this hypothesis. Each triple gives an edge, and two vertices have at most one common neighbor, so the sum of the binomial coefficients $`\binom{d_x}{2}`$ over degrees is at most $`\binom n2`$. Apply convexity to the average degree.

If $`c>(n-a+2)+2(n-a+1)`$, even an edge $`xy`$ with both degrees at least two is impossible. The nonprogressions containing both its ends number at most $`n-a+2`$. Those missing $`x`$ must contain all neighbors of $`x`$, so taking two such neighbors gives a bound of $`n-a+1`$ on the ground excluding $`x`$. Use the same argument for $`y`$. Thus in this range the graph consists of stars and isolated points and there are at most $`n-1`$ triples through $`p`$.
