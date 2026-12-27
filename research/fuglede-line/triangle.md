# A four-point packing test in characteristic three

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/3037>

**Theorem.** Let $`A,B`$ be a spectral pair of size $`m=3^v s`$ in the cyclic group of order $`N=3^n h`$, with $`3\nmid hs`$. Suppose

```math
\theta=h/s\le4,\qquad h\equiv s\bmod 3.
```

Then $`v\le n`$, $`\theta\in\{1,4\}`$ and all spectral partners of $`B`$ have a common tiling complement.

In particular, the theorem rules out $`N/m=360/13`$, the first fractional possibility in the [density argument](https://github.com/1337isnot1337/solved-conjectures/blob/c48ba57be33dc59ce500891b562a7714f17cbb9c/research/fuglede-line/dense-cyclic.md). Indeed $`h/s=40/13`$ there. It also gives common complements at every index $`4\cdot3^a`$, $`a\ge0`$.

## 1. Setup and preliminary packings

Use the notation and weighted splitting rule of the [smallest-prime argument](https://github.com/1337isnot1337/solved-conjectures/blob/fc471b0b632eb8253c78eb7f3022ff9b30c2e2aa/research/fuglede-line/smallest-prime.md) with $`p=3`$. Work in $`\mathbb Z_{3^n}\times H`$, $`H=\mathbb Z_h`$. Positions run from 1 to $`n`$ in order of increasing significance for rows and decreasing significance for columns. For $`d\mid h`$, the assertion $`F(i,d)`$ means that the Fourier sum of $`B`$ at order $`3^{n+1-i}d`$ is nonzero. At infinity use order $`d`$. Failure at a finite position gives equal child sums in every column prefix there, weighted by any character of $`H`$ of order $`d`$.

Let $`I`$ be the positions where $`F(i,1)`$ fails and $`J`$ the remaining finite positions. Put $`K`$ equal to the splitting positions on the row side. Over a common $`H`$ label, a first difference of columns must be in $`K`$ and a first difference of rows in $`I`$. The record and prefix bounds in the cited argument give

```math
a=v-|I|\ge0,\qquad 3^a\le\theta,\qquad
|K\cap[1,b]|\le a+|I\cap[1,b]|.
```

For a nontrivial order $`d\mid h`$, call a position in $`I`$ usable if $`F(i,d)`$ holds there and $`F(j,d)`$ holds at every earlier $`j\in J`$. Also call infinity usable if the tests hold on $`J\cup\{\infty\}`$. Let $`W`$ be the set of nonzero frequencies of $`H`$ whose order has at least one usable position. These tests depend only on orders.

We pack translates of every partner of $`B`$. Over each chosen label in $`H`$ use all ternary words with a prescribed record at $`I`$, free on $`J`$. Within a label, the first difference is in $`J`$. For any two labels we require that the first difference of their prescribed records, possibly infinity, be usable for the order of the label difference. This suffices since an earlier difference can only be at a free position. Each resulting difference is forbidden between rows by the nonzero Fourier sum. Thus $`k`$ labels give a packing of size $`k3^{n-|I|}`$, which forces $`k3^a\le\theta`$. Equality gives a common complement.

If $`a=1`$, even two labels at any frequency in $`W`$ give a contradiction, by differing at a usable position or taking equal records for infinity. Thus $`W`$ is empty. Prescribe all column digits in $`I`$, with choices allowed to depend on the full lower column prefix. Every selection has size $`3s`$. Its counts on $`H`$ are divisible by three. Indeed the argument under “Divisibility of selected counts” in the cited proof applies whenever there is no usable position, and the trivial frequency also has sum divisible by three. The argument under “Finding the branch” there with sentinel $`r=0`$ now gives a contradiction. Both steps use only the displayed bounds and those divisibilities. Since $`3^a\le4`$, we have $`a=0`$, hence $`v\le n`$.

## 2. Turning a triangle into four labels

Three distinct elements of $`H`$ determine three nontrivial orders of differences. We can realize these three orders on the three perfect matchings of four distinct labels, each order on the two edges of its matching. To see this, work on each prime-power factor independently. The three exponents of the local orders are either all equal or have a strictly smaller one with the other two equal. In the latter case take two pairs at the smaller order, separating their base points by the larger order. This works also when the smaller exponent is zero, by repeating each base point locally. In the all-equal case use four identical local labels for exponent zero. For a positive common exponent the prime must be at least five. Indeed three labels at that order already require three different residues at the branching digit, and three does not divide $`h`$. Use four multiples $`0,1,2,3`$ of a local element of that order. Combine the coordinates by the Chinese remainder theorem. Each global order is nontrivial, giving distinct labels.

Suppose no four-label packing as above is possible. Such a packing would give $`\theta=4`$ and finish the proof. When $`I=\varnothing`$, no three frequencies $`x,y,x+y`$ can all belong to $`W`$. Otherwise the triangle $`0,x,x+y`$ gives four labels, and all six differences can use infinity.

When $`I\ne\varnothing`$ put $`r=\min I`$. Let $`E\subseteq W`$ denote the frequencies with $`r`$ usable and $`S\subseteq E`$ those with at least one additional usable position, possibly infinity. We claim

```math
(E+W)\cap S=\varnothing .
\tag{1}
```

Otherwise realize the triangle with frequencies $`x\in E`$, $`y\in W`$ and $`x+y\in S`$ on the three matchings. Two of the matchings allow the use of $`r`$, and the third allows a later position, possibly infinity. Indeed if the order of $`y`$ allows a later position, take its matching as the third one. Otherwise $`y`$ allows $`r`$, so take the matching for $`x+y`$ as the third. Assign digit zero at $`r`$ on one pair of the third matching and one on the other pair. Within each pair prescribe a difference at the chosen later position, or use identical records for infinity. This gives the excluded packing. All tests are unchanged by signs.

## 3. Selected counts modulo three

Work in $`\mathbb Z[\zeta_h]/3\mathbb Z[\zeta_h]`$ with Fourier transform $`\widehat f(x)=\sum_{t\in H} f(t)\zeta_h^{xt}`$. Inversion is valid since $`h`$ is a unit. In particular the transform of a product has support in the sum of the supports. No field hypothesis is needed.

Prescribe column digits at all positions of $`I`$ by any functions of their full lower column prefixes. The resulting count function $`f`$ on $`H`$ has total $`s`$, hence constant Fourier component $`s/h=1`$ modulo three. Its transform is supported in $`\{0\}\cup W`$. For a frequency outside this union there is a first failure on $`J\cup\{\infty\}`$ and all prescribed positions before it in row order have weighted splitting. As in section 1 this makes the sum divisible by three. More explicitly, at a finite failure each of its three equal child totals undergoes the same division by a power of three from the remaining prescriptions. The results are algebraic integers since they are actual sums. At infinity the zero total remains zero.

When $`v=0`$, both $`I,K`$ are empty. Each label occurs at most once, so $`f^2=f`$. By section 2 the square of $`f-1`$ has zero transform on $`W`$. But $`(f-1)^2=1-f`$. Thus $`f=1`$ modulo three, so every label occurs and $`s=h`$. Every partner also projects bijectively to $`H`$, giving complement $`\mathbb Z_{3^n}\times\{0\}`$.

Suppose $`v>0`$. Leave $`r`$ free while prescribing the other positions of $`I`$ and call the count function $`g`$. Its transform is supported on $`S`$. Indeed its total is $`3s`$. Failure of the weighted test at $`r`$ gives divisibility since that position is free and no prescriptions remain after it in the column tree. A failure at an earlier $`j\in J`$ does likewise. If $`r`$ is usable but there is no additional usable position, use the first failure on $`J\cup\{\infty\}`$ as for $`f`$. All earlier prescribed positions have weighted splitting since $`r`$ was left free.

At any reached column prefix $`w`$ just before $`r`$, let $`T_i`$ be the count function over that prefix with child $`i`$ taken at $`r`$. These are indicators, since there is no position of $`K`$ smaller than $`r`$ by the prefix bound. Put $`D=T_i-T_j`$ for two different children. Its transform is supported on $`E`$. The total difference is zero, a failed test at $`r`$ gives equal weights, and a failure in $`J`$ at a smaller position gives divisibility separately inside each child.

## 4. Using products of indicators

We show that every such $`D`$ has zero transform on $`S`$. By (1) the product of $`D`$ with any function supported in Fourier space on $`W`$ has zero transform there. This applies to differences of two full selections, to $`f-1`$, and to any other difference of indicators at $`r`$.

If $`r\notin K`$, the three child label sets are disjoint. For distinct $`i,j,k`$ we have $`(T_i-T_j)(T_i-T_k)=T_i`$. Hence each indicator, and therefore $`D`$, has zero transform on $`S`$.

Suppose $`r\in K`$. Let $`c`$ be the first member of $`I\setminus K`$ above $`r`$ in row numbering, or infinity if there is none. Every member of $`K`$ strictly between $`r`$ and $`c`$ lies in $`I`$ by the prefix bound. With the given prescriptions at positions greater than $`r`$, let $`f_i,f_j`$ be full selections taking the indicated child at $`w`$ and making equal choices everywhere else. Within the chosen child of the ancestor at $`c`$, or in the whole selection if $`c=\infty`$, no prefix other than $`w`$ at $`r`$ can contribute a label in the support of $`D`$. Such a first difference would have to be at a prescribed position of $`K`$.

For finite $`c`$ take a selection $`f'`$ changing only the choice at this ancestor to a different child, with the prescriptions in the new subtree arbitrary. Since $`c\notin K`$, this child has disjoint label set from the old one. Contributions outside this ancestor cancel. Consequently

```math
D(f_i-f')=DT_i,\qquad D(f_j-f')=DT_j .
```

Both products have zero transform on $`S`$. Adding them gives $`D(T_i+T_j)=D`$. For $`c=\infty`$ use $`D(f_i-1)+D(f_j-1)=D(T_i+T_j-2)=-D`$ instead. This proves the assertion in all cases.

Finally $`g`$ is the sum of the three full selections taking a common digit at $`r`$ throughout, once for each choice of that digit. Their pairwise differences are sums of functions $`D`$, so their transforms agree on $`S`$. Their sum vanishes there modulo three. Thus $`g`$ is identically zero modulo three, for every prescription.

The branch and deletion argument from the [smallest-prime proof](https://github.com/1337isnot1337/solved-conjectures/blob/fc471b0b632eb8253c78eb7f3022ff9b30c2e2aa/research/fuglede-line/smallest-prime.md) applies. It uses just the prefix bound with $`a=0`$ and the separate divisibility of $`g`$ at each label. It gives full branching at $`r`$ over every lower column prefix and label. Deleting this position divides $`m,N`$ by three at unchanged $`s,h`$, and a common complement in the shorter problem lifts to one for all original partners. Induction on $`v`$ proves the theorem.
