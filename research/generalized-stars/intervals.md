# A greedy interval bound for generalized stars

**Partial result for [#1893](https://github.com/1337isnot1337/solved-conjectures/issues/1893).** For [Question 6.4 of Bucić, Draganić, Sudakov and Tran](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=28), we determine the order of the Turán number in every uniformity when the final degree is maximal. Ties are allowed, and the earlier degrees may occur in any order. A [further result](first.md) allows the first degree to exceed the final one and gives the additional terms needed in that case.

Use the [rooted star convention](README.md) and take $`n\ge r\ge2`$ with positive integer degrees $`d_1,\ldots,d_{r-1}`$. Call $`i`$ a split if $`d_i>1`$, and assume at least one split. Write
```math
 D(i,j)=\prod_{k=i}^{j-1}d_k,\qquad
 F=\max_{\substack{1\le i\lt r\\d_i>1}} n^i\min\{n,D(i,r)\}^{r-i}.
```

In the [conditional support reduction](reduction.md) of [PR 1920](https://github.com/1337isnot1337/solved-conjectures/pull/1920), a relation $`R\subseteq[n]^r`$ is obstructing if in **every** coordinate order there are a split $`i`$ and a position $`j>i`$ such that fixing the first $`i`$ coordinates leaves at most $`D(i,j)`$ possible values at position $`j`$, for every realized prefix. Let $`M`$ be the largest size of such a relation.

## Bounds

For arbitrary degrees as above,
```math
 M\le\max_{\substack{1\le i\lt j\le r\\d_i>1}}
 n^{r-(j-i)}\min\{n,D(i,j)\}^{j-i}.
```

If $`b=d_{r-1}`$ is maximal then
```math
 \frac{F}{(4r)^r}\le E_r(n,d)\le U M\le U F,
 \qquad C=2r!(r^2+1),\qquad U=2r^r(r^2C)^{r!}.
```
Thus both $`M`$ and the Turán number have order $`F`$ up to constants depending only on $`r`$. When $`D(1,r)\le n`$ the minimum in each term can be dropped. When $`D(1,r)\ge n`$, the suffix starting at the first split gives $`F=n^r`$, and the full relation is obstructing by testing the final coordinate from that split.

For example, take $`r=7`$, $`n=16`$ and $`d=(2,2,1,1,1,2)`$. The first two degrees have product four and the last two have product two. Even so, the last degree is maximal and the bound gives $`M\le F=2\cdot 16^6=33\,554\,432`$.

## Proof

In an obstructing relation, start with no coordinates chosen. For each remaining coordinate, take the largest size of its support over all assignments to the chosen coordinates, counting an unrealized assignment as zero. Append a coordinate minimizing this number. Repeat to give a single order for the whole relation. A related greedy choice using entropy increments occurs in the [small-uniformity checker](order.py).

Let $`i,j`$ witness obstruction in this order. Conditioning on more coordinates can only decrease the maximum support of the target at position $`j`$. At every step from $`i+1`$ through $`j`$ that target is still available. The greedy choice therefore has at most $`\min\{n,D(i,j)\}`$ possible values given any realized prefix. Allowing $`n`$ choices at every other step proves the interval bound.

Now suppose $`b`$ is maximal, so $`b>1`$. A term ending at $`j=r`$ already occurs in $`F`$. For $`j\lt r`$ put $`m=j-i`$ and $`P=D(i,j)`$. If $`D(i,r)\ge n`$ the suffix from $`i`$ gives $`n^r`$, which suffices. Otherwise $`P\le b^m`$ and $`bP\le D(i,r)\le n`$. Hence
```math
 P^m\le b^m P^{m-1}=b(bP)^{m-1}\le b n^{m-1}.
```
It follows that $`n^{r-m}P^m\le n^{r-1}b`$, the term for the final split. This gives $`M\le F`$.

The [finite reduction](direct.md#two-sided-reduction) gives $`E_r(n,d)\le U M`$. For the other direction, the [direct construction](direct.md#a-direct-construction-using-all-the-descendants) uses the number of descendants of a level-$`i`$ node, which is at least $`D(i,r)`$. For every split $`i`$ it gives
```math
 n^i\min\{n,D(i,r)\}^{r-i}\le (2r)^r\binom{r}{i} E_r(n,d).
```
Taking the maximum and using $`\binom{r}{i}\le 2^r`$ proves the remaining inequality.

## Comparison

Fix $`r\ge7`$, take an integer $`x\ge2`$, and put $`n=x^r`$ and $`d_i=x`$ for every level. A suffix of length $`m`$ contributes $`n^r/x^{m(r-m)}`$. Thus $`F=n^r/x^{r-1}`$ since $`m(r-m)-(r-1)=(m-1)(r-1-m)\ge0`$ for $`1\le m\lt r`$. Each of the following earlier upper estimates has larger order as $`x`$ grows.

* At the root of the [recursive bound](chains.md), each pivot $`h`$ incurs $`n^r/x^{\min(h+1,r-h)}`$, at least $`n^r/x^{\lfloor(r+1)/2\rfloor}`$.
* The [successive suffix bound](suffix-entropy.md) includes the term $`n^r/x^2`$.
* In the [large-product bound](large.md), $`B=x^{r-2}`$, so the error term is $`n^r/x^4`$.

The [matching suffix construction](small.md#proof-of-every-lower-bound) is prior work. These comparisons concern the displayed upper estimates only.

## Verification

[StarGreedy.lean](StarGreedy.lean) proves the interval bound for obstructing relations and transfers it to star-free families. [StarGreedySuffix.lean](StarGreedySuffix.lean) proves the three inequalities for maximal final degree and removes the caps when the total product fits. The [verification script](verify_suffix.sh) checks the expanded statements and the seven-uniform example. The comparison of earlier estimates is a written argument. The constant-factor order for arbitrary degree lists in all uniformities remains open here.

With the pinned dependencies built, run from the repository root.
```sh
cd lean
lake env bash ../research/generalized-stars/verify_suffix.sh
```
