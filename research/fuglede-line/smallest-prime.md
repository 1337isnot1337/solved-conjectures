# A reduction using the smallest prime in the complementary factor

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/3037>

The [binary index proof](https://github.com/1337isnot1337/solved-conjectures/blob/3d2dc3a5166643cdf8c15f7d005d22b0b804d045/research/fuglede-line/binary-index.md) used a prior count of pure prime-power zeros from Fourier frames. A variant allows a deficit in the count. This removes the frame hypothesis from that argument and allows an arbitrary prime.

**Proposition.** Let $`G=\mathbb Z_{p^n}\times H`$, where $`p`$ is prime and $`H=\mathbb Z_h`$ has order $`h>1`$ prime to $`p`$. Let $`q`$ be the smallest prime divisor of $`h`$. Suppose $`B`$ has a spectral partner $`A`$ in $`G`$, of common cardinality $`m=p^v s`$ with $`p\nmid s`$. Put $`\theta=h/s`$. If

```math
\theta<p^2,\qquad \theta\le q,
```

then $`v\le n`$, $`\theta\in\{1,q\}`$ and all partners of $`B`$ have a common tiling complement.

In particular $`p=2`$, $`\theta=3`$ gives the common complement at index three times any power of two. No divisibility assumption on the cardinality is needed. The two size inequalities still restrict the general problem.

## Counts with a possible deficit

Use the notation of the binary index proof, with base $`p`$. Rows are numbered from the low end starting at one, and columns are numbered in the opposite direction. The order test $`F(i,d)`$ says that the character sum of $`B`$ at order $`p^{n+1-i}d`$ is nonzero, for $`d\mid h`$. Use $`F(\infty,d)`$ at order $`d`$. For finite $`i`$, failure of the test means that column counts weighted by a character of order $`d`$ on $`H`$ split equally among the $`p`$ children at $`i`$ for every lower column prefix. This is the same coefficient comparison with $`\Phi_{p^{n+1-i}}`$ over $`\mathbb Q(\zeta_h)`$.

Let $`I`$ denote the positions where $`F(i,1)`$ fails and $`J=[1,n]\setminus I`$. Write $`K`$ for the even splitting positions of $`A`$, meaning splitting into equal counts across all $`p`$ children. Within a fixed $`H`$ label, first differences among rows must be in $`I`$ and first differences among columns must be in $`K`$, by orthogonality.

Write $`\alpha=|I|`$, $`a=v-\alpha`$. Prescribing the digits at $`I`$ on the column side divides the count by $`p^\alpha`$, so $`a\ge0`$. The rows over each $`H`$ label inject into their digits at $`I`$. Thus $`m\le hp^\alpha`$, giving $`p^a\le\theta<p^2`$. Consequently $`a=0`$ or $`1`$.

Take row depth $`b`$ and column depth $`n-b`$. The product of the two class sizes is divisible by $`m`$ for any two nonempty classes, by the commuting selector calculation in section 1 of the binary index proof. It applies in base $`p`$ because two rows that already differ by depth $`b`$ are orthogonal separately on each of the indicated column classes, by weighted splitting. The two minimum $`p`$-adic valuations are at most $`v-|K\cap[1,b]|`$ and $`v-\alpha+|I\cap[1,b]|`$, as splitting costs one drop at each position and refinement never increases the minimum. The minima can be attained independently, so

```math
|K\cap[1,b]|\le a+|I\cap[1,b]| .
\tag{1}
```

## The only packings needed

Fix $`d>1`$ dividing $`h`$. Any $`k\le q`$ labels $`0,h/d,\ldots,(k-1)h/d`$ have all nonzero pairwise differences of order $`d`$. Put one copy of a digit set with free positions $`J`$ over each label. A packing of this form has size $`k p^{n-\alpha}`$, against the required index $`\theta p^{n-v}`$. Strict excess is impossible. In case of equality, $`h=k p^a s`$ forces $`a=0`$, $`v\le n`$ and $`k\in\{1,q\}`$, since $`p\nmid h`$ and $`q`$ is the smallest prime of $`h`$.

If $`F(j,d)`$ holds throughout $`J\cup\{\infty\}`$, use $`q`$ labels and prescribe zeros on $`I`$. The order exclusions give a common packing, as in section 2 of the binary index proof. Its size is at least the index. Otherwise let $`j`$ be the first failure on that list.

For $`a=1`$, even one position $`i\in I`$ before $`j`$ with $`F(i,d)`$ would give a packing on $`\min(q,p)`$ labels by assigning different digits there and zero on the rest of $`I`$. This exceeds the index since $`\theta/p<\min(q,p)`$. For $`a=0`$, two such positions would give a packing on $`\min(q,p^2)`$ labels by assigning different two-digit words there. This reaches or exceeds the index. In each packing a difference across labels first occurs at a chosen position or at an earlier free position. Within a label the tests $`F(i,1)`$ for $`i\in J`$ suffice.

Assume no packing has finished the proof. For each $`d>1`$ we therefore have a first failure $`j`$ on $`J\cup\{\infty\}`$, with at most $`1-a`$ earlier positions of $`I`$ satisfying $`F(i,d)`$.

## Divisibility of selected counts

For $`v=0`$ we have $`a=\alpha=0`$ and $`I=\varnothing`$. At each nontrivial character on $`H`$, the unweighted multiplicity function of the $`H`$ labels in $`B`$ has Fourier sum divisible by $`p`$ in $`\mathbb Z[\zeta_h]`$ by the failure at $`j`$. Fourier inversion multiplied by $`h`$ now gives $`h\,c(t)\equiv s\bmod p`$ at each label, where $`c(t)`$ is its count. Rational algebraic integers are integers, so the congruence holds in $`\mathbb Z`$. Every count is nonzero, giving $`s=h`$ since $`s\le h`$. Every partner projects bijectively to $`H`$ by the first difference rule. Use $`\mathbb Z_{p^n}\times\{0\}`$ as the complement.

Take $`v>0`$. For $`a=1`$ put $`r=0`$, a sentinel outside the list of positions. For $`a=0`$ put $`r=\min I`$. Prescribe the column digits at $`I\setminus\{r\}`$, allowing each choice to depend arbitrarily on the full lower column prefix. Each selection has $`ps`$ columns. We claim that the count of each label $`t`$ is divisible by $`p`$.

Indeed, fix a nontrivial character on $`H`$ of order $`d`$. When $`r>0`$ and $`F(r,d)`$ fails, the free position $`r`$ has weighted splitting and there are no prescriptions left below it in row numbering. Otherwise every prescribed position before $`j`$ in row numbering has weighted splitting. For $`a=1`$ there are no exceptions. For $`a=0`$ the only possible exception when $`j>r`$ is the free position $`r`$, and for $`j<r`$ there are no earlier prescriptions. At a finite $`j`$ the $`p`$ equal child sums are each divided by the same power of $`p`$ by the remaining prescriptions, summing at free positions and retaining one equal part at prescribed positions. The resulting sums are algebraic integers since they count actual selected columns with their weights. Thus their sum is divisible by $`p`$. For $`j=\infty`$ the original zero sum stays zero. Fourier inversion proves the claim.

## Finding the branch

Take $`c`$ to be the smallest member of $`I\setminus K`$ greater than $`r`$, or $`n+1`$ if none exists. As in section 4 of the binary proof the divisibility property holds in each subtree just below $`c`$ in column order. For finite $`c\le n`$ the children at any reached prefix have disjoint label sets since $`c\notin K`$. Compare the selection of a given child to that of one lacking the label, leaving all other choices fixed.

Below $`c`$, every prescribed position belongs to $`K`$. By (1) at most one member of $`K`$ below $`c`$ is free, since the allowed slack $`a`$ is one when $`r=0`$ and zero when $`r>0`$. Pass the separate divisibility down the tree through each prescribed position by choosing any child, and through each free position outside $`K`$ by disjointness of the child label sets. If there is no free position in $`K`$, one reaches individual columns, an impossibility.

At the unique free position $`b\in K`$ below $`c`$ each child contributes zero or one selected column for a given label, as all remaining possible first differences over that label are prescribed. Their sum is zero modulo $`p`$. The $`p`$ contributions must therefore agree, and can be varied independently, so they are constant for each child. Averaging over independent uniform choices below those children shows that the actual label counts in the children are equal. Indeed each column has the same survival probability. Thus $`b\in I`$, forcing $`a=0`$ and $`b=r`$.

This proves $`v=\alpha\le n`$. By (1) no smaller position belongs to $`K`$, so every present label at a parent of $`r`$ occurs exactly once in every child. Keep column digit zero at $`r`$ and delete the position, prescribing the row digit as any function of its full lower row prefix. Section 5 of the binary proof carries over verbatim with $`p`$ children. Earlier first differences still give the required weighted splits, while rows agreeing through $`r`$ give equal contributions from all $`p`$ columns paired over a lower prefix and label. Induction on $`v`$ applies at the same $`\theta`$. Inserting a zero in the shorter complement works by the same argument with matching orders and unit multiples of a spectral partner. This proves the proposition.
