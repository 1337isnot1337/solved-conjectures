# Two copies of every small gap set

This note supplies the hook count for [the quadratic initial interval](QUADRATIC.md). It builds on the [two-copy argument](LARGE-TILT.md#two-copies-of-a-gap-set) in Cinna Davis's project. That argument gives $`2|G|-1`$ when $`n\ge18\max G`$ and $`m\ge\max G`$. We lower the factor to seven in large sizes and remove the loss except for diagrams on two lines. The main change is to count disjoint paths through a rectangle of cells.

**[Theorem in Lean](HookTwoCopies.lean).** Suppose a nonrectangular partition of $`n\ge501`$ has $`m`$ cells off its longest line. Let $`G`$ be a nonempty finite set of positive integers whose complement in the nonnegative integers is closed under addition. Put $`p=\max G`$ and $`g=|G|`$. If $`7p\le n`$ and $`p\le m`$, then the number $`H`$ of cells of hook length in $`G`$ satisfies

```math
 H\ge2g,
```

except when the shape or its transpose has just two rows $`(L,m)`$. In that case Lean gives the lower bound $`H\ge 2g-[L-m+1\in G]`$.

For two rows, equality follows directly from the hook lists $`[1,m]`$ and $`[1,L+1]\setminus\{L-m+1\}`$. Exclude these cases. We have $`1\in G`$. The case $`p=1`$ follows from two corners. For $`u\le p`$ the count of gaps through $`u`$ is at least $`u/2`$. Indeed at the first gap $`v\ge u`$ the pairs $`i,v-i`$ cannot both be nongaps, so there are at most $`(v-1)/2`$ positive nongaps through $`v`$. If $`u\lt v`$, subtract the $`v-u-1`$ nongaps strictly between them.

## Two cuts

Choose the first row $`a`$ with fewer than $`p`$ cells strictly below it and the first column $`w`$ with fewer than $`p`$ cells strictly to its right. Both indices are at least two by $`m\ge p`$. Each of the two diagrams starting at these cuts has at least $`p`$ cells and keeps its hooks. By the [rook inequality](HOOK-GAPS.md#a-counting-proof-with-rooks) each therefore supplies at least $`g`$ cells of gap hook length. If the cell $`(a,w)`$ is missing we are done.

Put $`q=p-1`$. The rectangle of $`a`$ rows and $`w`$ columns has

```math
 aw\ge n-2q\ge5p+2,\qquad aw\ge5n/7+2\ge359.
```

### A long row or column at a cut

If $`\lambda_a\ge p`$ or $`\lambda'_w\ge p`$, transpose so that $`b=\lambda_a`$ is the larger. Let $`\beta`$ be the diagram below row $`a`$. In row $`a-i`$ the missing integers among $`[1,p]`$ come from rows below it by [first-row cancellation](PROOF.md#setup). At most $`i`$ omissions come from the other rows down to row $`a`$. An omission from row $`j`$ of $`\beta`$ requires

```math
 \lambda_{a-i}+i+j-\beta_j\le p,\qquad\text{so}\qquad \beta_j\ge i+j.
```

Over all $`i`$ the latter omissions number at most $`|\beta|`$, by assigning the cell $`(j,i+j)`$ of $`\beta`$. For each $`i`$ they number at most $`\sqrt q`$, since $`\beta_j\ge j`$ forces a square of side $`j`$.

* Suppose $`b\ge2p`$. There are no omissions from $`\beta`$. Rows $`a,a-1`$ supply at least $`2g-1`$. A nonempty $`\beta`$ adds a corner. Otherwise $`a\ge3`$, and row $`a-2`$ suffices when $`g\ge3`$. If $`g=2`$, failure requires the three omitted lengths $`x,y,x+y`$ all in $`G`$, with $`x,y`$ the consecutive row differences plus one among the last three rows. This forces $`x=y=1`$. Then the three rows are equal and nonrectangularity gives a corner above them.
* Otherwise $`aw\lt4p^2`$, so $`n\ge501`$ gives $`p\ge11`$. Also $`a\ge3`$ since $`w\lt2p`$. If $`a\ge4`$, rows $`a-3`$ through $`a`$ and $`\beta`$ give at least $`4g-6-|\beta|/2\ge2g`$. Here the rook inequality on $`\beta`$ gives at least $`|\beta|/2`$ gap hooks. If $`a=3`$, then $`n\lt8p`$, so $`p\ge63`$. The three rows alone give at least $`3g-3-3\sqrt q\ge2g`$.

## Counting paths between the cuts

Now $`a,w\lt p`$. Transpose so that $`a\le w`$. In particular $`a\ge6`$, $`w\ge19`$ and $`a+w\ge38`$. Write

```math
 A_i=\lambda_{a-i}-w\quad(0\le i\lt a),\qquad
 B_j=\lambda'_{w-j}-a\quad(0\le j\lt w),\qquad
 e=A_0,\quad f=B_0.
```

Both lists are nonnegative, nondecreasing and sum to at most $`q`$ apiece. In particular $`e\lt w/5`$, $`f\lt a/5`$. The intersection of the two diagrams at the cuts contains at most $`(e+1)(f+1)`$ cells. We will find at least this many gap hooks outside their union.

For $`1\le i\le r\lt a`$, $`1\le j\le s\lt w`$, the hook at $`(a-i,w-j)`$ is $`i+j+1+A_i+B_j`$. It strictly increases on each row and column in these coordinates. Set $`M=r+s+1+A_r+B_s`$. The number of positive nongaps through $`M`$ is at most

```math
 \max\{\lfloor M/2\rfloor,\ M-\lceil p/2\rceil\}.
```

It suffices to find $`r\gt f`$, $`s\gt e`$ satisfying

```math
 D=r+s-A_r-B_s-2(e+f)\gt3,\qquad
 E=A_r+B_s+e+f\le p/2-3. \tag{1}
```

Indeed take the first row and then the last column, using their common cell once. This path has $`r+s-1`$ distinct lengths through $`M`$. Subtracting the nongap bound gives at least $`e+f+\min\{\lceil(D-3)/2\rceil,\lceil p/2\rceil-2-E\}\ge e+f+1`$ gap hooks by (1). Remove the path, leaving a smaller rectangle. At step $`h`$ starting with $`h=0`$, the path is shorter by $`2h`$ and still has distinct lengths through $`M`$. For $`0\le h\le\min(e,f)`$ these paths together give at least

```math
 \sum_{h=0}^{\min(e,f)}(e+f+1-2h)=(e+1)(f+1).
```

### Choosing the rectangle

Put $`\rho=q/(aw)\lt1/5`$. For $`r\le2a/3`$ we have $`A_r+2e\le3q/a`$ since $`q\ge re+(a-r)A_r`$. For $`r\le a/2`$ also $`A_r+e\le2q/a`$. The same rules hold for $`B`$.

For $`a\le8`$ use $`r=\lfloor a/2\rfloor`$, $`s=\lfloor17w/20\rfloor`$. Here $`B_s+2f\le20q/(3w)`$ by the same argument. Using $`w\ge45`$ gives

```math
 \begin{aligned}
 D&\ge w/4-5a/6-3/2\gt3,
 \\ E/q&\le 2/a+20/(3w)\le 2/a+20a/(3\cdot359)\lt0.45.
 \end{aligned}
```

The last bound follows by convexity on $`[6,8]`$. This proves (1) since $`501\le aw+2q\le(a+2)q`$ gives $`q\ge51`$.

For $`a\ge9`$ choose $`r=\lfloor a/2\rfloor`$ for $`a\le11`$ and $`r=\lfloor2a/3\rfloor`$ otherwise.

* For $`\rho\le1/6`$ use $`s=\lfloor2w/3\rfloor`$. Then $`D\ge w/6-3/2`$ when $`a\le11`$ and $`D\ge(a+w)/6-2`$ otherwise. Both exceed three since $`w\ge33`$ when $`a\le11`$. Also $`E/q\le 2/9+3/33`$ or $`E/q\le3/a+3/w\lt0.36`$ respectively, enough since $`q\ge19`$. The latter bound uses convexity of $`3/a+3a/359`$ for $`12\le a\le19`$ and $`w\ge a`$ thereafter.
* For $`\rho\gt1/6`$ take $`s`$ maximizing $`T=s-B_s`$ over $`0\le s\lt w`$. Put $`v=q-wf`$ and $`R=w-1-f-T\ge0`$. Since $`B_j\ge j-T`$, summing the excesses over $`f`$ gives $`R(R+1)/2\le v`$. Consequently
  $`T-2f\ge5w/6-1-3q/w`$ and $`B_s+f\le2q/w+w/4`$.
  These follow from $`\sqrt{2v}\le3v/w+w/6`$ and $`\sqrt{2v}\le2v/w+w/4`$ respectively. Hence $`D`$ is at least $`7w/30-a/10-3/2`$ when $`a\le11`$ and at least $`7w/30+a/15-2`$ otherwise. Both exceed three. Also $`q\ge60`$ and $`w/4\le1.5q/a`$, so $`E/q\le3.5/9+2/33\lt0.45`$ for $`a\le11`$. For $`a\ge12`$ we have $`E/q\le4.5/a+2/w\lt0.455`$, using $`w\ge30`$ at $`a=12`$ and $`w\ge19`$ otherwise. This again gives (1).

The fixed choices all have $`r\gt f`$ and $`s\gt e`$. For the maximizing choice we have $`T\ge w-1-f-\sqrt{2q}`$, so $`s\ge T+f\ge w-1-\sqrt{2q}\gt w/5\gt e`$ by $`q\lt w^2/5`$. This completes the proof.

## Lean proof

[The verification script and commands](QUADRATIC.md#verification-and-credit) cover this argument. [The cut construction](HookPathLine.lean) uses row and column indices starting at zero. [The path count](HookPathCount.lean) and [choice of rectangle](HookPathSize.lean) give the estimate [between cuts](HookPathProfiles.lean).

At a long cut [the row bound](HookPathRows.lean) uses columns directly. Suppose row $`a-i`$ has length $`L\ge p`$. If column $`L-p+i+u`$ (counting from zero) has height at most $`u`$ in $`\beta`$, the cells to its right including that column have distinct hook lengths at most $`p`$. Thus the row contributes at least $`g-i-u`$. For the four rows take $`u`$ to be the height of column $`i`$ in $`\beta`$. For three rows at $`p\ge63`$, take $`u=\lfloor p/7\rfloor`$ since $`(u+1)^2\gt p\gt|\beta|`$. When the cut is at least $`2p`$ long, [the bottom-row argument](HookPathBottom.lean) supplies any missing hook or an extra corner.
