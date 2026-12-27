# The endpoint contribution at a fixed modulus

OpenAI Codex and Cinna Davis, 27 December 2026

Use the [admissibility condition and the model](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/CORRECTIONS.md) for a fixed $`d\ge2`$. Put $`D=d-1`$, let $`k`$ maximize $`\log(k+1)/(D+k)`$ and set $`q=D+k`$, $`C_d=\log(k+1)/q`$. We write $`M`$ for the least term and $`r=M\bmod q`$. Thus $`k=2`$ when $`d=2`$ and $`k\ge3`$ otherwise. We consider $`r=0,1`$ and, when $`d=2`$, also $`r=2`$.

Let $`A`$ be admissible with minimum $`M`$, contained in $`[M,(k+1)M+J)`$ with $`J`$ as in the [endpoint estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/ENDPOINTS.md). Suppose that $`A`$ differs in $`O(1)`$ positions from
```math
 P=\bigcup_{j=1}^k\{x\in[jM,(j+1)M):x\equiv1+j(r-1)\pmod q\}.
```
As usual $`w(A)=\sum_{x\in A}1/x`$. The asymptotics below concern any sequence of such sets for $`M\to\infty`$.

**Proposition.** We have
```math
 w(A)\le C_d+\frac{b_r+o(1)}M
```
and the bound is attained to the indicated precision. The three coefficients are
```math
 \begin{aligned}
 b_0&=\sum_{j=1}^k\frac{1/2+(j-1)/q}{j(j+1)}+\frac1{k+1},
 \\ b_1&=\frac k2+\frac{k}{2(k+1)}+\frac{D}{q(k+1)},
 \\ b_2&=\frac56\qquad (d=2).
 \end{aligned}
 \tag{1}
```
In particular the largest is $`b_1`$. Indeed $`b_0\lt3/2`$ by $`k\le q`$ and telescoping, whereas $`b_1\gt3/2`$ for $`k\ge3`$. For $`d=2`$ we have $`b_0=13/18`$ and $`b_1=13/9`$.

## 1. How positions are counted

We use the table and the two-interval case of the endpoint estimate cited above. Its hypotheses hold since $`w(A)\to C_d`$. All terms outside the model are within $`o(M)`$ of the junctions $`jM`$ for $`2\le j\le k+1`$. Indeed the [stability result](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/STABILITY.md) gives this through $`(k+1)M`$, including the first endpoint $`M`$. For terms above $`(k+1)M`$ use Sections 1 and 3 of the [packing proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/PACKING.md) with total index $`k+1`$ and numbers of summands $`2,\ldots,k+1`$. Their residues with remainders cover all classes. Thus every integer from $`(k+1)M+O(1)`$ up to the cutoff is a forbidden sum of smaller terms.

In comparisons with a specified admissible set that also differs from $`P`$ in $`O(1)`$ positions, we count discrepancies within $`o(M)`$ of $`jM`$ at weight $`1/j`$ in the units $`M w`$. The error is $`o(1)`$ since there are only boundedly many discrepancies. We can take the neighborhoods large enough to include every exceptional term and all their bounded translates from one junction to another used below. Outside these neighborhoods only missing model terms need be considered, and we may ignore any losses there. The terms of $`A`$ are spaced at least $`d`$ apart.

For evaluating a progression we use, for $`a\asymp M`$ and $`b=a+mq\asymp M`$,
```math
 \sum_{u=0}^{m-1}\frac1{a+qu}
 =\frac1q\log\frac b a+\frac12(1/a-1/b)+O_d(M^{-2}),
 \tag{2}
```
by the trapezoid rule.

## 2. Residue one

Use as reference all integers congruent to 1 modulo $`q`$ in
```math
 [M,(k+1)M+D+q\tbinom{k+1}{2}).
 \tag{3}
```
A sum of $`s`$ terms for $`2\le s\le k`$ cannot reach another term with remainder between $`0`$ and $`D`$, by residues. For $`s=k+1`$ the only possible remainder is $`D`$ and the least sum with that remainder is the excluded right endpoint. Larger $`s`$ overshoot. Spacing handles a single summand. Formula (2) gives $`b_1`$.

Write $`X_u=M+qu`$. Let $`h`$ count the missing $`X_u`$ for $`0\le u\le R`$, where $`R\to\infty`$ and $`R=o(M)`$, chosen large enough for the comparisons below. We have $`X_0\in A`$. The possible extra terms at or above $`(k+1)M`$ have the form
```math
 Z_u=(k+1)M+D+qu,\qquad u\ge0
```
by the endpoint table. At most $`\binom{k+1}2+kh`$ of them occur. In fact take the first $`k`$ available $`X_i`$ and let $`s`$ be the sum of their indices. Then $`s\le\binom{k}2+(k-1)h`$ since index zero is present. The index $`s+i`$ is forbidden for every further available index $`i`$ through $`R`$. There are at most $`s+k+h`$ exceptions through $`R`$, which includes every extra index for large $`M`$. The reference (3) already has $`\binom{k+1}2`$ such terms.

For $`k\ge3`$ the only possible changes of residue among earlier terms are from 1 to 2 near $`2M`$ and from 1 to 0 near $`kM`$. In each region assign the shifted term to the adjacent position of residue 1. There is no double occupancy by spacing. Thus these changes provide no net gain up to $`o(1)`$ in the units $`M w`$. The $`h`$ holes near $`M`$ cost $`h+o(1)`$ and the possible gain at $`(k+1)M`$ is at most $`kh/(k+1)+o(1)`$. This proves the bound for $`k\ge3`$. We consider $`k=2`$ below.

## 3. Residue zero

Write $`M=qm`$, $`L=M-1`$ and $`t_j(u)=jL+1+qu`$. Take the following reference set.

1. Use $`t_j(u)`$ for $`1\le j\le k`$, $`0\le u\lt m`$, except that $`t_j(0)`$ is replaced by $`t_j(0)+1`$ for $`2\le j\le k`$.
2. Add $`t_{k+1}(0)+1`$.

The spacing is at least $`q-1\ge d`$. Each term has form $`iL+e+qu`$ with $`1\le e\le i`$ and $`e`$ equal to 1 or 2. If a target with index $`j`$ is represented using at least two summands, the sum $`a`$ of their indices is at most $`j`$ since the target is below $`(j+1)L+2`$. Reduce modulo $`q`$ using $`L\equiv-1`$. The sum of the offsets $`e`$ of the summands, plus $`j-a`$ and the remainder, must equal the target offset modulo $`q`$. This sum is between 2 and $`j+D\le q+1`$, and at most $`q`$ if $`j\le k`$. At $`j=k+1`$ the target offset is 2. Hence the only possibility anywhere is a sum equal to 2, for a shifted term with $`u=0`$. This requires $`a=j`$, zero remainder, and two unshifted terms with $`u=0`$, whereas there is only one. This proves admissibility. The $`k`$ progressions in (2) now have endpoints $`jM+1-j`$ and $`(j+1)M+1-j`$. The shifts by one cost $`O_d(M^{-2})`$ in total, and the last term gives the addition $`1/(k+1)`$ to $`b_0`$.

Suppose $`k\ge3`$. For comparison, use one place for each pair
```math
 \{t_j(u),t_j(u)+1\},\qquad 1\le j\le k,\quad0\le u\lt m .
```
After the following adjustment, all terms fit these places apart from the final positions $`t_{k+1}(u)+1`$, $`u\ge0`$. Indeed at a junction $`jM`$ the endpoint table allows just the two residues of $`t_j(u)`$ and $`t_j(u)+1`$. For negative $`u`$ the latter equals $`t_{j-1}(m+u)`$, so the permitted pair on that side starts **one earlier** than the displayed place for row $`j-1`$. On that side use the pair $`\{t_{j-1}(m+u)-1,t_{j-1}(m+u)\}`$ instead. This convention changes no counts. In detail, take $`R\to\infty`$, $`R=o(M)`$ to include all exceptional terms in $`|u|\le R/2`$ at the junctions. Use the modified pairs at each internal junction for $`-R\le u\lt0`$ and the displayed pairs elsewhere. In the overlap-free transition regions all terms have the ordinary residue. At the last junction only the residue of $`t_{k+1}(u)+1`$ is allowed. Each place holds at most one term, and the reference occupies every place.

Each $`t_{k+1}(u)+1`$ in $`A`$ with $`u\gt0`$ forces a vacant place. Indeed it forbids $`t_k(u)`$ by subtraction of $`M`$. If the place is occupied it must contain $`t_k(u)+1`$, and the same argument continues downwards. The first row allows only $`t_1(u)=M+qu`$. The summand removed at each step differs from $`M`$ since $`u\gt0`$. Thus some place with this $`u`$ is vacant. These vacancies are different for different $`u`$, and each costs at least $`1/k+o(1)`$ against a gain of $`1/(k+1)+o(1)`$. The reference includes the position at $`u=0`$. This proves the bound here.

## 4. The two-row case

Let $`d=k=2`$, $`q=3`$. Write
```math
 X_u=M+3u,\qquad Y_i=2M-1+i.
```
For $`i`$ near 0 the first row has model residue $`i\equiv1-r`$ and the second has $`i\equiv0`$ modulo 3. Near $`3M`$ the only allowed residue is that of $`2M-1`$. Choose all comparison windows as in Section 1. In particular $`R\to\infty`$, $`R=o(M)`$ can be chosen so that $`|i|\le R`$ for all changes to the permitted residues near $`2M`$. Take $`h`$ to count the missing $`X_u`$ with $`0\le u\le R`$. When $`u\ge1`$, each of $`Y_{3u+1},Y_{3u+2}`$ requires $`X_u`$ missing, by adding $`M`$ with remainder 0 or 1.

We use the following two counting observations.

* Between two occupied points of a progression of step 3 with $`s`$ missing progression points between them, at most $`2s`$ off-progression terms fit by spacing 2. The number of interior terms is at most $`\lfloor3(s+1)/2\rfloor-1\le2s`$. Thus the gain in count over the progression is at most half the number of off-progression terms.
* For a term $`Y_i`$ with $`i\not\equiv1-r`$, exactly one of $`M+Y_i,M+Y_i+1`$ has the allowed residue near $`3M`$, and that position must be missing. The positions so excluded are distinct by spacing.

### 4.1. Residue one

Here both rows belong to the progression (3). Let $`l`$ count the off-progression terms near $`2M`$, and let $`l_0`$ of these have $`i=3u+1`$ or $`3u+2`$ with $`u\le0`$. Enclose the exceptional terms between two occupied progression points within $`o(M)`$ of $`2M`$, possible since only boundedly many points are missing. The gain in count is at most $`l/2`$. Also $`l-l_0\le h`$ since at most one of the two terms for each $`u\ge1`$ can occur.

The $`l_0`$ terms exclude distinct positions $`3M+1+3u`$ with $`u\le0`$. Those with $`u\lt0`$ cost one term each below $`3M`$, and the one with $`u=0`$, if present, removes a position from the upper bound of Section 2. Indeed index zero is always among the exceptions to the forbidden triple sums there, since three distinct nonnegative indices have positive sum. The net change from (3) in the units $`M w`$ is at most
```math
 -h+l/4+(2h-l_0)/3+o(1)\le o(1).
```

### 4.2. Common right-hand count for residues zero and two

In both cases take the triples with $`i=3u,3u+1,3u+2`$ for $`1\le u\le R`$ near $`2M`$. Allow one reference term per triple, at $`Y_{3u}`$. Let $`b`$ be the number of double triples and $`j`$ the number of empty triples. We have $`b\le h`$. Count also as extra the positions
```math
 Z_u=\begin{cases}
 3M-1+3u & (r=0),
 \\ 3M+3u & (r=2)
 \end{cases}
 \qquad (u\ge1).
```
There are at most $`h+j`$ of them in $`A`$. In fact each forbids $`Y_{3u}`$ by subtraction of $`M`$ with remainder 0 or 1. If the triple is occupied it then requires the hole at $`X_u`$. Every extra index is at most $`R`$ by Section 1. Including the $`h`$ holes, this accounts for a change in $`M w`$ of at most
```math
 -h+(b-j)/2+(h+j)/3+o(1)\le-(h+j)/6+o(1).
 \tag{4}
```
In particular, if $`Y_3`$ is absent then $`h+j\ge1`$.

### 4.3. Residue zero

Use the reference in Section 3, which includes $`3M-1`$. Its left part at the middle junction, up to and including $`i=2`$, is the progression with indices $`\ldots,-5,-2,1`$. Start sufficiently far to the left at an occupied point of that progression within $`o(M)`$ of $`2M`$. Let $`l`$ count off-progression terms through $`i=0`$ and write $`\iota=\mathbf 1_{\{Y_2\in A\}}`$. Then the gain in count on this left part is at most $`(l+\iota)/2`$. Indeed the first counting observation also applies at the end. If $`s`$ final progression points after the last occupied one are missing, there are $`3s+1`$ positions through $`i=2`$, allowing at most $`\lfloor(3s+1)/2\rfloor\le2s`$ terms.

Each of the $`l`$ terms excludes a distinct reference position at or below $`3M-1`$ by the second observation. This gives a change of at most $`(l+\iota)/4-l/3+o(1)`$. If $`\iota=0`$ this suffices. If $`\iota=1`$, the gain in count is integral, so it is zero or negative for $`l=0`$, and for $`l\ge1`$ the change in weight is at most $`1/6+o(1)`$. Now $`Y_3`$ is absent by spacing, so (4) pays for this change as well.

### 4.4. Residue two

Write $`M=3m+2`$. For comparison use the list
```math
 X_0,\ldots,X_m,\qquad Y_1,\qquad Y_{3u}\ (1\le u\le m).
```
Its weight by (2) is $`C_2+(2/3+o(1))/M`$. The two contributions to the coefficient are $`5/12`$ from the progression ending just before $`2M+1`$ and $`1/4`$ from the one starting at $`2M-1`$ and ending just before $`3M`$, with $`Y_0`$ moved to $`Y_1`$.

Through $`i=-1`$ the reference indices are $`\ldots,-7,-4,-1`$. Let $`l`$ count off-progression terms on this part near $`2M`$. The gain in count is at most $`l/2`$, by the same terminal calculation with $`3s`$ remaining positions. The $`l`$ exclusions near $`3M`$ are at or below $`3M-3`$, so this part and its exclusions contribute at most $`l/4-l/3+o(1)`$.

It remains to allow for indices $`0,1,2`$ and the possible addition of $`3M`$. If $`Y_0`$ or $`Y_1`$ occurs then $`3M`$ is forbidden. With at most one of these three terms and $`3M`$ forbidden there is no gain. The only double is $`Y_0,Y_2`$, and this forces $`Y_{-1}`$ missing. In that case we will sharpen the previous count. Indeed the $`s\ge1`$ missing final progression terms through $`-1`$ allow at most $`\lfloor(3s+1)/2\rfloor-1`$ off-progression terms **before** $`Y_0`$, since the distance from the last retained progression term to $`Y_0`$ is $`3s+1`$.

If none of $`Y_0,Y_1,Y_2`$ occurs the lost reference term more than pays for $`3M`$. If only $`Y_2`$ occurs, $`Y_3`$ is absent, and (4) saves $`1/6`$ against the possible gain of $`1/3`$. Thus it suffices to check the double more carefully.

In the double case let $`s`$ be as above. At most $`2s-1`$ terms occur in the terminal gap before $`Y_0`$, so $`l`$ is at most twice the total number of missing progression terms through $`-1`$ minus one. If $`l\ge1`$, the total gain in count through $`i=2`$, including the double, is at most $`(l+1)/2`$. Charging the $`l`$ exclusions, the change is at most $`(l+1)/4-l/3\le1/6`$ up to $`o(1)`$. If $`l=0`$ the missing term at $`-1`$ pays for the double. This proves the bound $`2/3+1/6=5/6`$.

Finally attain this bound by replacing $`Y_1`$ with $`Y_2`$, omitting $`Y_3`$ and adding $`3M,3M+3`$. The spacing is at least 2. Two first-row terms with a remainder cannot reach $`Y_2=2M+1`$ by distinctness or a later $`Y_{3u}`$ by residues. Up to $`3M+3`$, three first-row terms are impossible and two first-row terms with a remainder cannot reach the last two targets by residues. A sum involving one second-row term and a first-row term can only use $`Y_2`$ and $`M`$ in this range, giving $`3M+1`$ or $`3M+2`$. This verifies the construction and completes the proof.
