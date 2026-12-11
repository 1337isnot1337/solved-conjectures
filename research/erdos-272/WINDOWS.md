# A counting identity and seven-term windows

This is a partial result on [Erdős problem 272](https://www.erdosproblems.com/272). Let $`\mathcal F`$ be a family of distinct subsets of $`[N]`$ such that every two **distinct** members meet in a nonempty arithmetic progression (AP). Singletons and pairs are APs. The members themselves can be arbitrary.

**Theorem.** Suppose the family has no common element and the possible sizes of the intersections of distinct members are restricted to $`1,2,3,4,5,7,8`$. Then

```math
\lvert\mathcal F\rvert\le
1+\binom N2+2\left\lfloor\frac{N-1}{8}\right\rfloor
\le 1+\binom N2+\left\lfloor\frac{N-1}{4}\right\rfloor.
```

The second bound also holds for families with a common element, by [Yang, Theorem 1.4](https://arxiv.org/pdf/2607.23004#page=3). In fact the argument for a non-starred family bounds the last correction by the number of relevant nine-term progressions. The restriction is on intersections only. Members can be much larger than eight. Families of size at most one satisfy the bounds immediately, so we assume all members are nonempty.

The signed incidence method comes from [Bie](https://doi.org/10.5281/zenodo.24877040) and [Albayrak](https://doi.org/10.5281/zenodo.24894954). Albayrak's [Theorem 5.2](https://doi.org/10.5281/zenodo.24945214) treats intersections through five. Here a different choice of negative coordinates gives an identity for **all** lengths. We then treat the extra dependencies that occur for longer progressions.

## 1. A form with an exceptional residue class

For a set $`S`$ of $`m\ge1`$ integers let $`a_j(S)`$ count the $`j`$-term APs in $`S`$, counted once in increasing order. Define

```math
D(S)=1-m+\binom m2-a_3(S)-a_4(S)-a_7(S).
```

**Lemma 1.** For a progression $`P`$ of size $`m`$, $`D(P)=\mathbf 1_{6\mid m}`$. Every non-progression has $`D(S)\ge1`$.

Write $`A_j(m)=a_j([m])`$. Sorting by the difference gives

```math
A_{r+1}(m)=\sum_{d\ge1}(m-rd)_+,\qquad
A_{r+1}(m+1)-A_{r+1}(m)=\left\lfloor\frac{m}{r}\right\rfloor.
```

For an AP, affine rescaling leaves the counts unchanged. The difference $`D([m+1])-D([m])`$ equals $`m-1-\lfloor m/2\rfloor-\lfloor m/3\rfloor-\lfloor m/6\rfloor`$, which is $`-1`$ at residue zero, $`1`$ at residue five, and zero elsewhere modulo six. Start at $`m=1`$.

We use the integer case of [Bhattacharya–Ganguly–Shao–Zhao, Theorem 2.4](https://arxiv.org/pdf/1605.02994#page=27), namely $`a_j(S)\le A_j(m)`$. Here is a direct count. Divide the sorted list into $`r=j-1`$ successive blocks as equal in size as possible. For an increasing AP $`x_1,\ldots,x_{r+1}`$, let $`b_i`$ be the block of $`x_i`$. The sequence $`b_i-i`$ starts nonnegative, ends negative and drops by at most one per step. At its first passage to a negative value, $`b_i=b_{i+1}=i`$. That pair in block $`i`$ determines the AP. Summing the numbers of pairs in the blocks gives exactly $`A_{r+1}(m)`$, by division of $`m`$ by $`r`$.

It remains to exclude simultaneous equality at lengths three and four for non-progressions when $`6\nmid m`$. The proof is included because the three-term count alone has many maximizers.

## 2. The equality check

At the $`i`$-th point of the sorted set there are at most $`\min(i-1,m-i)`$ three-term APs with that midpoint. The sum equals $`A_3(m)`$. In case of equality, reflection across each point carries the entire shorter side into the set, including either side at an odd median.

After translation and scaling, the set is the union of two nonempty consecutive strings of even and odd integers, with centers at distance at most one. To see this for odd $`m\ge3`$, place the median at zero and its next neighbor at one. The set is symmetric. For each positive $`x\gt1`$, reflection at one puts $`2-x`$ in the set. There are no values strictly between zero and one. Thus $`x\ge2`$ and symmetry gives $`x-2`$ in the set. Descent proves the assertion.

For even $`m`$ place the two middle points at zero and one. Each $`x\lt0`$ reflects to $`-x`$ at zero, and each $`x\gt1`$ to $`2-x`$ at one. Composing these reflections moves each point two units towards the middle until it reaches zero or one. The empty interval between them rules out fractional parts. Each parity class is a consecutive string of that parity. Its left and right endpoints $`l,h`$ satisfy $`0\le l+h\le2`$ by the two reflections. The cases $`m\le2`$ need no equality argument.

Let the shorter and longer string sizes be $`u,v`$, with $`u+v=m`$. If $`v-u\le1`$, the two strings interleave to give a single interval. For odd $`m`$ both centers are zero, and for even $`m`$ the two equal-length strings have centers one unit apart. We assume $`v-u\ge2`$.

The even-step four-term count is $`A_4(u)+A_4(v)`$. For odd step $`d`$, each orientation uses two points of the shorter string $`2d`$ apart, so each gives at most $`(u-d)_+`$ choices. Also the first and last points lie on opposite strings. If their centers are $`c,c'`$, the bound in one orientation from these endpoints alone is

```math
\left(\frac{m+c'-c-3d}{2}\right)_+.
```

Indeed the first point lies between the left endpoint of its string and the right endpoint of the other string minus $`3d`$, with spacing two. The two bounds before truncation are integers differing by at most one, so their positive parts sum to $`(m-3d)_+`$. Hence

```math
a_4(S)\le U(u):=A_4(m-u)+A_4(u)
+\sum_{d\ge1,\ d\ {\rm odd}}\min\big((m-3d)_+,2(u-d)_+\big).
```

At $`u=\lfloor m/2\rfloor`$, the bound equals $`A_4(m)`$ by splitting the APs of an interval into even and odd steps. Put $`u_0=\lfloor(m+1)/3\rfloor`$. For $`1\le u\le u_0`$, the sum is $`\lfloor u^2/2\rfloor`$, since $`m\ge3u-1`$. Thus $`U`$ is discretely convex on this range and has its maximum at an endpoint. At $`u=1`$, $`U(1)=A_4(m-1)\lt A_4(m)`$ for $`m\ge4`$.

For $`u_0\le u\lt\lfloor m/2\rfloor`$, put $`b=m-2u`$, so $`2\le b\le u+1`$. On incrementing $`u`$, the odd-step sum gains

```math
\sum_{\substack{1\le d\le u\\ d\ {\rm odd}}}
\min(2,(b-d)_+)=b-1.
```

The even-step terms lose $`\lfloor(m-u-1)/3\rfloor-\lfloor u/3\rfloor\le\lceil(b-1)/3\rceil`$. This is strictly smaller than the gain unless $`b=2`$ and $`u\equiv2\pmod3`$, which forces $`6\mid m`$. For $`m=4,5`$ the same endpoint argument applies, and $`m=3`$ follows from the three-term count alone. This proves Lemma 1.

## 3. The signed incidence space

Use one column for the empty set and one for each pair, all with positive sign. The negative columns are the singletons and the APs of sizes three, four and seven. A row $`w(A)`$ records which of these sets are contained in $`A`$. Its signed inner product with $`w(B)`$ is $`D(A\cap B)`$.

First allow intersections of **any** positive sizes indivisible by six. Distinct rows are orthogonal for this form. Lemma 1 makes the form nonnegative on their span. Projection to the positive coordinates is therefore injective on the span, since a vector with only negative coordinates has strictly negative square unless zero. Thus

```math
\dim\mathop{\mathrm{span}}\{w(A):A\in\mathcal F\}
\le 1+\binom N2.
```

In any relation $`\sum c_Aw(A)=0`$, taking inner product against each row in turn shows that its support consists only of APs of lengths indivisible by six. In particular, for unrestricted member sizes this bounds the number of non-AP members plus the rank of the AP rows. It is important here to account separately for the dependencies of those AP rows.

## 4. Long rows in a dependence

Now assume all intersections of distinct members have lengths in $`\{1,2,3,4,5,7,8\}`$. Fix a relation and an AP $`A`$ of length $`m\ge7`$ in its support. Use the indices $`0,\ldots,m-1`$ in $`A`$. The consecutive seven-term windows have starting indices $`0,\ldots,m-7`$.

Each window is a negative coordinate, so another support row must contain it. Each such row $`B`$ is itself an AP. Its trace on $`A`$ is a contiguous interval of seven or eight points, because the trace is a progression containing two consecutive points of $`A`$. Thus each witness covers a singleton or two consecutive indices in the list of windows.

**Two disjoint blocks of covered indices cannot be adjacent.** Their traces on $`A`$ would overlap in exactly six consecutive points. The two witness progressions have steps dividing the step of $`A`$. Their intersection, if finer than that step, has at least eleven points. If the step agrees, there can be no additional point, since the overlap has a point of $`A`$ immediately to its left and right and both are absent from the intersection. Either outcome is forbidden.

Consequently there are at most three windows. Indeed, if there are at least two, index zero must be covered by a doubleton starting at zero. Otherwise a singleton at zero would forbid the block starting at one needed to cover index one. If there is a third index, it must be covered by the doubleton starting at one, since the block ending at one forbids starts at two. If there is a fourth index, it cannot be covered, since starts at both two and three are forbidden. Hence $`m\le9`$.

When $`m=9`$, the two doubletons are mandatory. No singleton can occur at zero or two. The total coefficient of the witnesses for each doubleton must be $`-c_A`$ by the extreme windows. At the middle window this requires the singleton block there to have total coefficient $`c_A`$. Its trace consists precisely of points one through seven of $`A`$. Its witness has the same step as $`A`$, since a finer one would have at least thirteen points and we just proved the bound nine for every support member. It cannot extend in either direction. Therefore the central seven-term AP itself belongs to the family.

For each fixed step $`d`$, the nine-term progressions that can occur with nonzero coefficient in **some** relation lie on the same residue class, because they must intersect. So do their central seven-term progressions. Their starting indices in that residue class have spread at most six. Distinct starts cannot differ by one, two or three. These differences would respectively give a six-point intersection between the two central progressions, the earlier central progression and the later full progression, or the two full progressions. There are at most two such starts. As $`8d\le N-1`$, there are at most $`2\lfloor(N-1)/8\rfloor`$ possible nine-term coefficients.

## 5. No other free coefficients

A relation vanishing on all nine-term rows cannot contain an eight-term row. Its two windows would require another support row containing both, hence the same eight points, contrary to distinctness and the length bound. With no rows of length eight or nine, the seven-term coordinates eliminate all seven-term rows.

For completeness, the remaining argument is the short-progression elimination of Albayrak cited above. For a five-term AP $`P=\{x-2d,x-d,x,x+d,x+2d\}`$ let $`L,R`$ be the two four-term windows, $`M=L\cap R`$, $`T=\{x-2d,x,x+2d\}`$, and $`E_\pm=\{x,x\pm2d\}`$. Directly on the columns,

```math
w(P)-w(L)-w(R)+w(M)-w(T)+w(E_-)+w(E_+)-w(\{x\})=0.
```

Eliminate each five-term coefficient using this relation, allowing APs outside the family during elimination. The remaining rows of sizes one through four are independent by their own columns in descending size order. Hence every original short relation is a sum of the displayed ones.

In a nonzero such sum, choose the smallest step $`d`$ with a nonzero five-term coefficient and take the least and greatest centers for that step. The left pair at the least and the right pair at the greatest cannot cancel, because the diameters of these pairs determine their step. They must be members. Different centers would make them disjoint. With a single center $`x`$ at step $`d`$, the middle triple $`M`$ cannot cancel either, since a contribution from a triple $`T`$ would require a smaller step.

A member missing $`x`$ must meet both outer pairs and the middle triple, hence contains both endpoints of $`P`$ and at least one of $`x\pm d`$. Its intersection with $`P`$ cannot be an AP unless it also contains $`x`$. This proves the contradiction.

The relation space thus injects into its coordinates on the possible nine-term rows. Rank plus nullity gives the theorem.

## Remaining obstacle

The weight of an intersection of size six is one. Take two overlapping seven-term intervals with six points in common. Each row has square zero and their difference has square minus two, so the positive projection argument fails. The window argument also uses the exclusion of size six. The present proof establishes no upper bound of the conjectured precision for arbitrary intersections.
