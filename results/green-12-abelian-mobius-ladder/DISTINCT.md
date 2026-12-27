# Fifteen different sums suffice

Let the rows be indexed cyclically from zero to four. Relabel the columns so that column $`j`$ sees rows $`j,j+1,j+2`$. The label of edge $`ij`$ is the sum $`x_i+y_j`$. Write $`L_{\rm dis}`$ for the number of tuples of [Green 12](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9) in which all fifteen labels are distinct.

**Theorem.** The full abelian inequality is equivalent to the existence of an absolute constant $`\eta>0`$ with the following property for all sufficiently large $`N`$. Let $`G`$ be any abelian group of order $`N`$ having a cyclic subgroup of prime order at least $`N/\log N`$. Suppose $`A\subseteq G`$ satisfies

```math
\begin{aligned}
 m=|A|&=\lfloor 2N^{3/5}\rfloor,
 \\ |A\cap(A+h)|&\le N^{1/5}\log N &&(h\ne0),
 \\ |A\cap(A+h)\cap(A+k)|&\le7 &&(0,h,k\ \text{distinct}).
\end{aligned}
```

Then $`L_{\rm dis}\ge\eta N^4`$.

This is a reduction. We do not know how to prove that every such set supplies the required number of tuples. The proof below can be read independently of the random ordering theorem.

## Counting all other labels

Let $`w=N^{1/5}`$, so $`m=O(w^3)`$. Write $`X\lesssim Y`$ for a bound by a constant times $`Y`$ times a fixed power of $`\log N`$. Put $`\lambda=\max_{h\ne0}|A\cap(A+h)|\lesssim w`$. Let $`T(a,b,c)`$ count the common columns of rows $`a,b,c`$. It is at most seven for three distinct rows, at most $`\lambda`$ for exactly two distinct rows and exactly $`m`$ for one. Also for $`a\ne b`$,

```math
 \sum_c T(a,b,c)\le m\lambda .
```

We will prove, writing $`L`$ for the count without distinctness,

```math
 0\le L-N(2m^5-m)-L_{\rm dis}\lesssim Nw^{14}=o(N^4).
```

The second term on the left counts the union of the two families with all rows equal or all columns equal. In each estimate below fix one row or one column at zero by the translation symmetry, saving a factor of $`N`$. We need a bound $`\lesssim w^{14}`$ after this normalization. There are only boundedly many patterns of equalities and choices of labels.

### Repeated rows or columns

With two distinct row values, at most two consecutive triples have all entries equal. The bound is $`Nm^2\lambda^3\lesssim w^{14}`$.

With three distinct row values there is a consecutive triple of distinct entries. Indeed a value occurring just once would otherwise have equal neighbours, and both remaining positions would have to have this same value as well. If no triple is constant we get $`7N^2\lambda^4\lesssim w^{14}`$. If one is constant the cyclic list up to translation and rotation is $`0,0,0,a,b`$. There are two triples on all three values. Choose $`a`$ in at most $`N`$ ways and sum over $`b`$ using one of these triples. This gives $`7N(m\lambda)m\lambda^2\lesssim w^{14}`$.

For four row values consider first $`0,a,0,b,c`$. Choose $`a`$, then sum the triples on $`0,a,b`$ and $`0,a,c`$ over $`b,c`$. The other three cost at most $`7^2\lambda`$, so the bound is $`7^2N(m\lambda)^2\lambda\lesssim w^{14}`$.

In the other case $`0,0,a,b,c`$ the two triples with a repeated value cost at most $`\lambda^2`$. Fix $`b\ne0`$. Expose the column $`z`$ on $`a,b,c`$, so $`b+z\in A`$. Summing the two remaining triples subject to $`a+z,c+z\in A`$ costs at most

```math
 \left(\sum_{a:\ a+z\in A} T(0,b,a)\right)^2
 \le (m1_A(z)+\lambda^2)^2 .
```

Indeed one first takes a common column $`y`$ of $`0,b`$. When $`y=z`$ there are $`m`$ choices of $`a`$, and otherwise at most $`\lambda`$. At most $`\lambda`$ of the $`m`$ possible $`z`$ lie in $`A`$. The total is at most $`2N\lambda^2(\lambda m^2+m\lambda^4)\lesssim w^{14}`$.

The same estimates apply to repeated columns by transposition and reversing cyclic order.

### Different rows and different columns

An equality of labels now uses two distinct rows and two distinct columns. Fix one such pair of columns at values $`0,h`$ with $`h\ne0`$, choosing $`h`$ in at most $`N`$ ways. The equality reads $`x_i=x_k+h`$ between one row seen by the first column and a different row seen by the second. A row seen by both has at most $`\lambda`$ choices. A row seen by just one has at most $`m`$ choices.

We use a saving for a row seen by just one of the two columns, say the column of value $`v`$. If the other four rows are fixed, expose a further column through the free row. There are at most $`\lambda`$ choices by the other two rows on this further column. Its value differs from $`v`$, so there are at most $`\lambda`$ choices for the free row. Thus the row and the further column together cost at most $`\lambda^2`$.

If the two columns have cyclic distance two, their triples share one row. The label equality determines one of the other four rows. Of the remaining three, at least one does not appear in the equality. Save on it as above, and bound each of the last two columns by seven. The result is at most $`7^2N\lambda m^2\lambda^2\lesssim w^{14}`$.

If they are adjacent, label the triples $`012`$ and $`123`$ in order. Suppose first the equality involves row 0 or row 3. It determines one of those two. Choose the other, both shared rows, and then row 4 together with a further column by summing a triple over this last row. The result is at most $`7^2N\lambda^2 m(m\lambda)\lesssim w^{14}`$.

Finally let the equality use rows 1 and 2. The data $`h,x_1,x_2`$ give, for a fixed orientation, a progression $`a,a+h,a+2h`$ in $`A`$, with $`a=x_k`$. Write $`s(z)`$ for the number of ordered representations of $`z`$ as a sum of two elements of $`A`$. We have

```math
 \sum_z s(z)^2=\sum_h |A\cap(A+h)|^2\le m^2(1+\lambda).
```

The kernel of doubling has size at most $`\log N`$, since it intersects the given odd prime subgroup trivially and injects into the quotient. Thus the number of progressions is at most

```math
 \sum_{u\in A}s(2u)\le\sqrt{m\log N\sum_zs(z)^2}\lesssim w^5.
```

Choose row 4 in at most $`N`$ ways. Take row 0 together with column $`401`$ and row 3 together with column $`234`$. Each costs at most $`\lambda^2`$ by the saving above, since the two other rows on each of these columns are already fixed. The last column costs at most seven. This gives $`\lesssim w^5 N\lambda^4\lesssim w^{14}`$, completing the count.

If Green's inequality holds, dividing by $`N^4`$ now gives a lower bound $`2^{15}-2\cdot 2^5-o(1)`$ for $`L_{\rm dis}/N^4`$. In particular any smaller fixed positive constant works.

## Constructing a sparse obstruction from any violation

We give the converse directly. For a nonempty subset $`B`$ of a finite abelian group $`H`$, let $`\rho`$ be its density and set $`D(B)=L(B)/(\rho^{15}|H|^{10})`$. If there is a counterexample, take a sufficiently high fixed Cartesian power of it to make $`D(B)`$ as small as desired. This works because counts and normalizations multiply.

Take $`G=H\times\mathbb Z/P\mathbb Z`$ with $`P`$ a prime tending to infinity, so $`N=|H|P`$ meets the prime subgroup condition eventually. Choose elements of $`B\times\mathbb Z/P\mathbb Z`$ independently with probability

```math
 q=\frac{m+2N^{11/20}}{\rho N},\qquad
 m=\lfloor 2N^{3/5}\rfloor .
```

Keep the other points out. With probability tending to one the sample has size at least $`m+N^{11/20}`$ by the variance bound. Its expected count of distinct-label tuples is at most

```math
 q^{15} \rho^{15} D(B) N^{10}
 =(2^{15}+o(1))D(B)N^4,
```

since there are $`|H|^{10}\rho^{15}D(B)P^{10}`$ tuples on the support before imposing distinctness. For any proposed $`\eta`$ we can fix the product power to make this expectation below $`\eta N^4/2`$ for all large $`P`$. Thus the count is below $`\eta N^4`$ with probability at least half.

With probability tending to one, every nonzero difference count is at most $`w\log N`$. Indeed from any larger collection of directed pairs with the same difference we can take $`j=\lfloor w\log N/3\rfloor`$ disjoint pairs, since each selection excludes at most three pairs including itself. The failure probability is at most $`N\binom Nj q^{2j}\le N(eNq^2/j)^j=o(1)`$.

For distinct $`0,h,k`$ call eight distinct starting points bad together if all eight translates of $`\{0,-h,-k\}`$ lie in the sample. Join any two of these starting points whose translates meet. If there are $`s`$ connected components, there are $`O(N^s)`$ choices of the eight points for fixed shifts. On a spanning forest, a root determines all other points in its component up to a bounded number of choices from the differences of the three shifts. Different components use disjoint sets of points.

Suppose first that one shift, say $`k`$, has nonzero prime coordinate. It has order at least $`P`$. A component on $`t`$ starting points $`T`$ uses at least $`t+2`$ points of the group. Indeed $`T\cup(T-k)`$ already has at least $`t+1`$. Equality requires one run of $`t`$ consecutive points in a single orbit of translation by $`k`$. For $`P>20`$ a translate of this run fits in its one-slot extension only by shifting it by zero or by $`-k`$. Hence $`T-h`$ supplies another point. The eight translates together use at least $`8+2s`$ points, so the expected number of such configurations is at most

```math
 O\left(\sum_{s=1}^8 N^{2+s}q^{8+2s}\right)=O(N^{2/5}).
```

If both shifts have zero prime coordinate there are only $`O_H(1)`$ choices of the shifts, and each component uses at least three points. Their contribution is $`O_H(\sum_{s=1}^8 N^s q^{3s})=o(1)`$. All constants here may depend on the fixed group and set chosen before $`P`$.

By Markov's inequality, with probability tending to one fewer than $`N^{11/20}`$ bad configurations occur. Choose a sample satisfying this bound, the size and pair bounds and the distinct-label upper bound. Delete one point of the union for each bad configuration still present. Then delete arbitrary further points to reach size $`m`$. Deletion cannot create a configuration or increase either count. Every triple intersection in the statement is now at most seven, and $`L_{\rm dis}<\eta N^4`$, proving the converse.

The trimming argument using connected components of translates was contributed by an independent Codex reader.
