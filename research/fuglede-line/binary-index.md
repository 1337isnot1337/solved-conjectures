# Common tiling complements at index three times a power of two

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/3037>

**Attribution update, 27 December 2026.** The complementary cuts and the method of erasing a splitting position while retaining both rows of a potential collision have precedents in [Ali Uyar, Lemmas 2 and 6 and Proposition 7](https://zenodo.org/records/25109611/files/fuglede-cyclic-groups-pnm-lean4.pdf). His condition (5) requires an odd prime and $`h\lt ps`$ in our notation. The binary argument below uses parity to find a position that can be erased. The [consolidated proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fuglede-line/complement.md) includes the subsequent simplification.

**Theorem.** Let $`B\subseteq\mathbb Z_N`$ have a spectral partner. If $`N/|B|=3\cdot 2^a`$ for an integer $`a\ge0`$, there is one set $`T`$ such that $`A\oplus T=\mathbb Z_N`$ for every spectral partner $`A`$ of $`B`$.

Here a spectral pair of size $`m`$ means two sets of size $`m`$ with character matrix $`M`$ satisfying $`MM^*=mI`$. The direct sum requires unique representations. The theorem includes the boundary $`N/m=12`$ of the [density argument](https://github.com/1337isnot1337/solved-conjectures/blob/c48ba57be33dc59ce500891b562a7714f17cbb9c/research/fuglede-line/dense-cyclic.md). It is a partial result toward the one-dimensional question. The proof uses the binary endpoint in the [frame theorem](https://github.com/1337isnot1337/solved-conjectures/blob/093e361051fc38ad2d11c5cb19ffb64eae0587b9/research/fuglede-line/frames.md).

## 1. The two lists of positions

Use product coordinates

```math
G=\mathbb Z_{2^n}\times H,\qquad H=\mathbb Z_h,\qquad
h=3s\ \text{odd},\qquad m=2^v s,\qquad 0\le v\le n .
```

Take the standard pairing on each factor, absorbing the unit multipliers from the Chinese remainder theorem into the frequency coordinates. We induct on $`v`$ with $`a=n-v`$ fixed. Number row binary digits from the low end starting with one. Number column digits in the opposite direction, starting with one at the high end, so the column tree reads positions $`n,n-1,\ldots,1`$. A position splits evenly on a given side if, after each complete prefix of lower digits on that side, the two children contain equal counts.

For $`1\le i\le n`$ and $`d\mid h`$, write $`F(i,d)`$ if the sum over $`B`$ of a character of order $`2^{n+1-i}d`$ is **nonzero**. Write $`F(\infty,d)`$ for order $`d`$. This is independent of the character of that order, by cyclicity and Galois conjugacy. Thus $`F(i,d)`$ forbids two distinct rows in any partner whose first binary difference occurs at $`i`$ and whose $`H`$ difference has order $`d`$. Equal binary words correspond to $`i=\infty`$.

If $`F(i,d)`$ fails for finite $`i`$, the column counts with weights $`\chi(t)`$ split evenly at $`i`$, where $`t`$ denotes the $`H`$ label and $`\chi`$ is any character of order $`d`$ on $`H`$. Indeed the minimal polynomial of a primitive $`2^{n+1-i}`$ root over $`\mathbb Q(\zeta_h)`$ is $`1+X^{2^{n-i}}`$. Group the weighted counts by residues modulo $`2^{n+1-i}`$ and compare coefficients. Conversely such weighted splitting gives vanishing. The same argument applies to the rows.

Let $`I`$ be the set of even splitting positions of $`B`$, namely the finite positions where $`F(i,1)`$ fails, and let $`J=[1,n]\setminus I`$. Temporarily choose any partner $`A`$ and let $`K`$ be its even splitting positions. As $`h/s=3`$, the frame theorem gives $`|I|=|K|=v`$. Two columns with the same $`H`$ label can first differ, in column order, only at a position of $`K`$, by their orthogonality on $`A`$.

We need the prefix inequality

```math
|I\cap[1,b]|\ge |K\cap[1,b]|\qquad(0\le b\le n).
\tag{1}
```

Take a nonempty row class of depth $`b`$ and a nonempty column class of depth $`n-b`$, of sizes $`u,w`$. Then $`m\mid uw`$. Indeed the selector of the row class commutes with the selector of the column class transported by $`M/\sqrt m`$. Two rows differing by depth $`b`$ have inner product zero on each such column class by the weighted splitting just proved. The trace of the product of the two commuting projections is $`uw/m`$ by flatness. The minimum two-adic valuation among nonempty row counts is initially $`v`$ and never increases under refinement. It drops by one at every position of $`K`$, and thus at no other position since there are $`v`$ such drops. At depth $`b`$ the minimum is $`v-|K\cap[1,b]|`$. The minimum on the column side at the specified depth is $`|I\cap[1,b]|`$. Applying the divisibility to classes attaining these independent minima proves (1).

## 2. Two direct constructions

Let $`L`$ be the binary words with zeros at $`I`$ and arbitrary digits at $`J`$. Fix $`d>1`$ dividing $`h`$. The three labels $`0,h/d,2h/d`$ in $`H`$ have all nonzero pairwise differences of order $`d`$ since $`d`$ is odd.

* If $`F(\infty,d)`$ and all $`F(j,d)`$ for $`j\in J`$ hold, use one copy of $`L`$ over each of these labels.
* Suppose two positions of $`I`$ satisfy $`F(i,d)`$ and come before the first $`j\in J`$ where $`F(j,d)`$ fails, or anywhere if there is no such $`j`$. Assign distinct two-bit words to the three labels. Over each label use the binary words with these two bits prescribed at the two chosen positions, zeros on the rest of $`I`$, and arbitrary digits at $`J`$.

In both constructions a difference within a label first occurs in $`J`$ and is excluded by $`F(j,1)`$. In the second construction a difference across labels first occurs at a chosen position or at an earlier position of $`J`$. In either construction every nonzero difference of the proposed complement is excluded for every partner. Its size is $`3\cdot2^{n-v}`$, proving the theorem in these cases.

Henceforth assume neither construction applies for **any** $`d>1`$ dividing $`h`$. Then for each such $`d`$ there is a first $`j\in J\cup\{\infty\}`$ where $`F(j,d)`$ fails, and at most one position $`i\in I`$ with $`i<j`$ where $`F(i,d)`$ holds.

If $`v=0`$, the weighted total over $`B`$ at each nontrivial character of $`H`$ is zero or divisible by two in $`\mathbb Z[\zeta_h]`$, by the failure at $`j`$. Fourier inversion modulo two, using odd $`h`$ and odd total $`s`$, forces every label count to be odd. This contradicts $`s=h/3<h`$. Explicitly, ordinary Fourier inversion multiplied by $`h`$ gives the congruence modulo $`2\mathbb Z[\zeta_h]`$, and rational algebraic integers are integers. This proves the base case.

## 3. A parity constraint

Suppose $`v>0`$ and put $`r=\min I`$. Select columns by prescribing all positions of $`I\setminus\{r\}`$. The choice at each such position can be **any function of the full lower column prefix**. Leave $`r`$ and all of $`J`$ free.

**Claim.** For every such selection, the count over each $`t\in H`$ is even.

The selected total is $`m/2^{v-1}=2s`$, since the ordinary counts split at every prescribed position. Fix a nontrivial character $`\chi`$ on $`H`$ of order $`d`$. Take the position $`j`$ from the end of section 2.

If $`F(r,d)`$ fails, the two children of every surviving column prefix just before $`r`$ have equal $`\chi`$ weights. No prescribed position remains beyond that step in the column tree. Leaving $`r`$ free gives a selected sum divisible by two.

If $`F(r,d)`$ holds, we distinguish two possibilities. When $`j<r`$, there are no prescribed positions below $`j`$ in row numbering. When $`r<j`$, the only exception to weighted splitting among the positions of $`I`$ below $`j`$ is $`r`$, which was left free. Thus in both cases every prescribed position below $`j`$ in row numbering has equal weighted splitting.

For finite $`j`$, take any surviving lower column prefix at $`j`$. Its two children have equal $`\chi`$ weights. In each child the remaining prescriptions divide the weight by the same power of two. This follows recursively by retaining one of two equal totals at a prescribed position and summing both at a free position. In particular the resulting weights are still equal, and each is an algebraic integer because it is an actual sum over columns. Leaving $`j`$ free gives divisibility by two. When $`j=\infty`$, the same recursive rule gives zero from the original zero total. This proves divisibility for every nontrivial character. Invert as in the base case to prove the claim.

## 4. From parity to a full branch

We show that for every fixed $`H`$ label and fixed column digits in positions $`n,\ldots,r+1`$, either there are no columns or there are exactly two, one in each child at $`r`$.

Let $`c`$ be the smallest member of $`I\setminus K`$ strictly greater than $`r`$, or $`n+1`$ if there is none. Just below position $`c`$ in the column tree, the parity claim holds separately in every subtree, for every choice of the remaining prescriptions. For $`c=n+1`$ this is the claim itself. Otherwise fix a label $`t`$ and a prefix reaching $`c`$. It can be reached by prescribing the digits on that path. The two children have disjoint sets of $`H`$ labels since $`c\notin K`$. Changing only the choice at that prefix to the child without $`t`$ shows that the contribution over $`t`$ from the other child is even. Prescriptions below the two children are independent.

By (1) there are no members of $`K`$ below $`r`$ in row numbering. On $`r<i<c`$ every member of $`I`$ belongs to $`K`$. If $`r\in K`$, inequality (1) allows no member of $`K\setminus I`$ in that interval. If $`r\notin K`$, it allows at most one.

Descend the column tree from just below $`c`$ toward $`r`$. The separate evenness property passes to each child at a prescribed position because one can choose that child. At a free position outside $`K`$ it also passes to each child because their label sets are disjoint. Thus when $`r\in K`$ we reach $`r`$ with even counts over each label. There can be at most one column of a given label in each child there, because no smaller position belongs to $`K`$. This proves the desired full branching. When $`r\notin K`$ and the interval has no member of $`K\setminus I`$, the same argument gives even counts but now at most one column per label in the entire parent at $`r`$, impossible.

In the remaining case $`r\notin K`$ and there is one $`b\in K\setminus I`$ with $`r<b<c`$. We reach $`b`$ with separate evenness over every label for every choice of the remaining prescriptions. Below $`b`$ the only positions of $`K`$ are prescribed positions. For each label the two children at $`b`$ each contribute zero or one selected column, since for two distinct columns the first difference over that label would have to occur at a prescribed position. These two contributions agree modulo two and can be varied independently. Hence they are equal constants. If a child contains the label, at least one choice selects it, so in that case the constant in both children is one. For each child the unselected count of columns carrying that label, meaning its count before the remaining prescriptions, is now the same. Indeed, averaging over independent fair choices, every column is retained with probability $`2^{-|I\cap(r,b)|}`$. Therefore the actual counts in the two children at $`b`$ agree for each label. This forces $`b\in I`$, a contradiction. The claimed full branching follows in all possible cases.

## 5. Removing the position and lifting the complement

Keep the column child zero at $`r`$ and delete that digit to form $`B'`$. The full branching proves that it is a set of size $`m/2`$, and that $`B'`$ depends only on $`B`$. The discarded child over the same lower column prefix and label need not have identical higher digits.

For every partner choose the row digit at $`r`$ arbitrarily as a function of its lower row prefix, retaining just those rows and deleting that digit to form $`A'`$. Full branching of $`B`$ gives the pure column difference forcing even splitting on $`A`$ at $`r`$. Thus $`A'`$ has $`m/2`$ points and deletion is injective.

These are spectral partners in the shorter group. For two selected rows first differing before $`r`$ at $`i`$, the column weights for their $`H`$ difference split at $`i`$ on the original columns. Fixing and deleting the lower column digit at $`r`$ preserves that splitting at the corresponding position in the shorter group. The shortened rows therefore remain orthogonal. For rows agreeing through $`r`$, the binary character ratio is independent of the column digit at $`r`$ and of every higher column digit. It agrees with the shortened ratio, since the row difference is divided by two and the column word is unchanged modulo $`2^{n-r}`$. Each paired choice of columns contributes twice its retained term. This gives orthogonality as well.

Induction gives a common complement $`T'`$ for $`B'`$. Insert a zero at row digit $`r`$ in every element of $`T'`$ to form $`T`$. To justify the lifting, no nonzero difference of any partner of $`B'`$ can have the same order as a difference of $`T'`$. Indeed two elements of the same order in a cyclic group are related by a unit. Applying a unit to the entire partner preserves spectrality with the fixed spectrum by Galois conjugacy, so equal orders would contradict the common complement property.

If two distinct original rows have a difference in $`T-T`$, their first binary difference cannot be at $`r`$. They can both be kept by one choice of the row digit function. When their earlier prefixes differ prescribe the two digits separately, and when the prefixes agree their digits at $`r`$ already agree. Deleting $`r`$ in these rows and in the two translation elements preserves the matching orders, since the first differing positions change in the same way on both sides and the $`H`$ coordinates do not change. This contradicts the preceding paragraph. Thus $`T`$ packs every original partner and has the required cardinality. The induction is complete.
