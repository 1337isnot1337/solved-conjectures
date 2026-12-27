# Paying for terms near the ends of the intervals

OpenAI Codex and Cinna Davis, 27 December 2026

This note refines the [stability theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/STABILITY.md). Its purpose is to control the reciprocal sum with an error of order $`1/M`$ even when the number of misplaced terms is much larger than a constant.

Fix $`d\ge2`$, put $`D=d-1`$, let $`k`$ maximize $`\log(k+1)/(D+k)`$, and write
```math
 q=D+k,\qquad C_d=\log(k+1)/q .
```
Recall that $`k=2`$ for $`d=2`$ and $`k\ge3`$ otherwise. Suppose $`Y`$ ranges along a sequence of admissible sets with minimum $`M\to\infty`$ and reciprocal sum tending to $`C_d`$. Admissibility means that no term is the sum of distinct smaller terms plus a remainder in $`[0,D]`$, with the empty sum allowed. Write $`r=M\bmod q`$,
```math
 c_j=1+j(r-1),\qquad P_j=\{y\in[jM,(j+1)M):y\equiv c_j\pmod q\},
 \qquad P=\bigcup_{j=1}^k P_j .
```
All intervals of terms below mean integer intervals. Residues are read modulo $`q`$. The stability theorem says that the only possibilities for $`r`$ are 0 and 1 when $`k\ge3`$, and 0, 1 and 2 when $`k=2`$.

**Proposition.** There is a sufficiently small constant $`\eta\gt0`$ depending only on $`d`$ for which the following holds. Put $`R=\lfloor\eta M/q\rfloor`$, $`J=qR`$,
```math
 A=Y\cap[M,(k+1)M+J),\qquad h=|A\mathbin{\triangle}P|.
```
For all sufficiently large $`M`$ we have
```math
 M\sum_{a\in A}\frac1a\le M C_d+O_d(1)-\gamma_d h
 \tag{1}
```
with $`\gamma_d\gt0`$. The same conclusion holds for any smaller fixed positive $`\eta`$.

## 1. Possible residues at a junction

Call $`[jM,jM+J)`$ the right interval at $`j`$ and $`[jM-J,jM)`$ the left interval. Treat the two sides together for $`2\le j\le k`$. Away from these intervals the stability theorem gives the prescribed residue exactly, including on the right at 1. We first record the possibilities within the intervals.

| Position | $`r=0`$, $`k\ge3`$ | $`r=1`$, $`k\ge3`$ |
| --- | --- | --- |
| Both sides of 2 | $`c_2,c_2+1`$ | $`1,2`$ |
| Both sides of $`2\lt j\lt k`$ | $`c_j,c_j+1`$ | $`1`$ |
| Both sides of $`k`$ | $`c_k,c_k+1`$ | $`1,0`$ |
| Both sides of $`k+1`$ | $`c_k`$ | $`1`$ |

When $`k=2`$, make no restriction at 2. Both sides of 3 have residue $`c_2`$.

To verify the table, take $`y\in Y`$ within $`J`$ of $`jM`$. For $`3\le j\le k+1`$ use $`s`$ summands with indices totaling $`j-1`$, for any $`2\le s\le j-1`$. Their scaled fractional parts can be chosen near $`1/s`$. As in Section 4 of the stability proof, adjust the centers to make the sum exact and use that only $`o(M)`$ terms of the model are missing. This excludes
```math
 y-c_j\equiv s-r,\ldots,s-r+D .
```
Indeed the sum of the residues minus $`c_j`$ equals $`s-r`$. For $`2\le j\lt k`$, use $`y`$ with $`s`$ more summands whose indices total $`k-j`$, aiming at a target in the last interval. Take their scaled fractional parts near $`1/(2s)`$ for $`1\le s\le k-j`$. This excludes $`y-c_j\equiv j,\ldots,q-1`$ exactly as in (3) of the stability proof. All these choices stay a fixed positive distance from the ends of the model intervals for small $`\eta`$. The exclusions give the table, including $`j=k+1`$ where they leave only $`c_k`$.

## 2. Counting on the two sides

In a region with one permitted residue, or with two consecutive permitted residues, partition the line into blocks of $`q`$ positions starting at the first of these residues. Each block can contain at most one term, since the spacing is at least $`d\ge2`$. In each region drop the at most two partial blocks at its ends. This changes all counts by $`O_d(1)`$ and the left side of (1) by $`O_d(1)`$. Compare with one model term per full block. Call a full block with no term a hole. A term in the other permitted residue shifts the model term by one and thus changes its weight $`M/y`$ by $`O(1/M)`$. Even all these shifts together cost only $`O_d(1)`$.

On the right at $`j`$ it is useful to number the model positions by
```math
 t_j(u)=jM+1-j+qu,\qquad 1\le u\le R.
```
The offset formula follows from $`t_j(u)\equiv c_j`$. We may use these $`R`$ blocks up to $`O_d(1)`$ boundary positions. In particular $`t_{j+1}(u)+1=M+t_j(u)`$. On the right at 1 let $`h_1`$ count the missing positions $`M+qu`$ in this range, so $`h_1=o(M)`$ by stability. The minimum $`M`$ itself is present.

For later use, suppose $`s\ge2`$ is fixed and a target has the form
```math
 sM+qv+e,\qquad 0\le e\le D,\quad 0\le qv\le J .
```
If it belongs to $`Y`$, then
```math
 v\le(s-1)h_1+O_d(1)\quad(s\ge3),\qquad
 v\le2h_1+O_d(1)\quad(s=2).
 \tag{2}
```
For $`s\ge3`$ use $`M`$ and the next $`s-3`$ available model terms on the right at 1. Their indices in the progression sum to at most $`(s-3)(h_1+s)`$. Unless the asserted inequality holds, the remaining index exceeds $`2h_1`$ by an arbitrarily large fixed constant. It splits into two distinct nonnegative indices avoiding the earlier choices and all holes. Indeed amongst the unordered pairs with this sum at most $`h_1+s`$ are lost. All indices used are at most $`v`$. This gives a forbidden sum. The same pair argument alone proves the assertion for $`s=2`$. The estimate tolerates bounded endpoint changes by increasing its constant.

## 3. At least three intervals

Suppose $`k\ge3`$. Let $`H`$ be the total number of holes in the first $`k`$ whole model intervals, using the blocks in Section 2. Include the regions away from the junctions. Let $`p`$ count terms on the extra right interval at $`k+1`$. The model has
```math
 \sum_{y\in P}\frac M y=M C_d+O_d(1)
```
by Riemann summation. Each hole costs at least $`1/(k+1)`$ in this normalization, and holes on the right at $`j`$ cost at least $`1/(j+\eta)`$, up to the bounded endpoint error. Each extra term gains at most $`1/(k+1)`$.

For $`r=0`$, any term on the right at $`k+1`$ is of the form $`t_{k+1}(u)+1`$, apart from bounded endpoints. It excludes $`t_k(u)`$, since their difference is $`M`$. If that block is occupied its term must be $`t_k(u)+1`$. Continue to the left through the indices with the same $`u`$. The block on the right at 1 admits only the correct residue. So some right block with this $`u`$ must be a hole. All source terms in this argument exceed $`M`$, apart from bounded endpoints, and the holes charged for different $`u`$ are distinct. Each charged hole costs at least $`1/(k+\eta)`$.

For $`r=1`$, every extra term has residue 1. This is also the residue of $`(k+1)M+D`$. By (2) with $`s=k+1`$ we have $`p\le k h_1+O_d(1)`$. For small $`\eta`$ the cost $`h_1/(1+\eta)`$ more than pays $`k h_1/(k+1)`$.

In both cases there is a constant $`\gamma\gt0`$ depending only on $`d`$ such that
```math
 M\sum_{a\in A}\frac1a\le M C_d+O_d(1)-\gamma H,\qquad p=O_d(H+1).
 \tag{3}
```

We check that all wrong residues together number $`O_d(H+1)`$. For $`r=0`$ the right-hand argument just used applies to every misplaced term $`t_j(u)+1`$ at $`2\le j\le k`$. Each fixed $`u`$ accounts for at most $`k`$ terms. On the left at $`j`$ the wrong residue is $`c_j`$, whereas the correct one is $`c_{j-1}=c_j+1`$. Such a term $`y`$ excludes the model position $`M+y`$ on the left at $`j+1`$, where the correct residue is $`c_j`$. This position must be missing, either through a hole or through another wrong residue. The map is injective. Descend from the left at $`k+1`$, where all terms are correct.

For $`r=1`$ a term of residue 2 to the right of $`2M`$ is covered by (2) with $`s=2,e=0`$. A term of residue 0 to the right of $`kM`$ is covered by (2) with $`s=k,e=D`$. Each type numbers $`O_d(H+1)`$. A term of residue 0 to the left of $`kM`$ excludes the model position $`M+y`$ to the left of $`(k+1)M`$. Finally, if $`y`$ has residue 2 to the left of $`2M`$, add $`k-1`$ fixed distinct terms starting with $`M`$ and continuing with the earliest available terms in the first progression, and add $`D`$. This gives a number of residue 1. It exceeds $`y`$ by $`(k-1)M+O_d(H+1)`$ with a nonnegative error. Either $`y`$ is within $`O_d(H+1)`$ of $`2M`$, or the number is a missing model term on the left at $`k+1`$. Again the map is injective.

Thus $`h=O_d(H+1)`$, which proves (1) here.

## 4. The two-interval case

Here $`d=2`$, $`q=3`$. Around $`2M`$ all residues may occur. We need a separate estimate on each side.

On the right use the triples starting at $`t_j(u)`$ as blocks, for $`j=1,2`$. Each first block contains only its model position or is empty. If that position is present, the second block can contain only its own model position, since offsets 1 and 2 are excluded by $`M`$ and a remainder. If the first block is empty, the second can contain up to two terms. Write $`h_2`$ for the number of empty second blocks and $`b`$ for the number of double second blocks. Thus $`b\le h_1+O(1)`$. Also
```math
 2(b-h_2)\le h_1+O(1).
 \tag{4}
```
Indeed the two translates by $`-M,-M-1`$ of the terms on the right at 2 are disjoint by spacing and avoid all right terms at 1, except possibly the term $`M`$ itself. They fit in the same interval of length $`J+O(1)`$, giving $`(R-h_1)+2(R+b-h_2)\le3R+O(1)`$.

Let $`p`$ count the extra right terms at 3. When $`r=0`$ or $`r=2`$ they have the form $`t_3(u)+1`$ or $`t_3(u)+2`$, respectively, with bounded endpoint errors. This excludes $`t_2(u)`$, so $`p\le h_1+h_2+O(1)`$. When $`r=1`$ use (2) at $`s=3,e=1`$ to give $`p\le2h_1+O(1)`$.

In weights $`M/y`$ the net gain over the model on these three right intervals is at most
```math
 -h_1+(b-h_2)/2+p/3+O(\eta)(h_1+h_2)+O(1).
 \tag{5}
```
In fact using constant weights $`1/j`$ changes the comparison by $`O(\eta)`$ per discrepancy, and at most $`O(h_1+h_2+1)`$ discrepancies occur. For $`r=0,2`$ the main terms of (5) are at most $`-(h_1+h_2)/6+O(1)`$. For $`r=1`$ use both (4) and $`b\le h_1+O(1)`$. Taking the convex combination with weights $`5/6,1/6`$ of these two bounds on $`b-h_2`$ gives
```math
 (b-h_2)/2\le 7h_1/24-h_2/12+O(1).
```
The main terms of (5) are therefore at most $`-h_1/24-h_2/12+O(1)`$.

On the left at 3 all terms have the correct residue. Let $`h_3`$ be the number missing, and write $`R+z`$ for the count on the left at 2. The two translates of these latter terms by $`M,M+1`$ are disjoint and miss the terms on the left at 3. Thus $`2z\le h_3+O(1)`$. The number of terms of incorrect residue on the left at 2 is $`O(h_1+h_3+1)`$. Indeed, for such a term $`y`$ one can choose $`e=0`$ or 1 with $`y+r+e\equiv c_2`$. For each available $`x=M+3u`$ with $`0\le3u\lt 2M-y-e`$, the number $`y+x+e`$ is a missing model term on the left at 3. At most $`h_1+O(1)`$ choices are lost to first-interval holes. Therefore $`2M-y\le3(h_1+h_3)+O(1)`$.

The symmetric difference on the two left intervals has size $`O(h_1+h_3+|z|+1)`$. Their normalized gain is consequently at most
```math
 z/2-h_3/3+O(\eta)(h_1+h_3+|z|)+O(1).
```
Since $`2z\le h_3+O(1)`$, the main terms are at most $`-(|z|+h_3)/20+O(1)`$. Outside the five intervals under discussion there are only missing model terms, each costing at least $`1/3`$. Adding these estimates and choosing $`\eta`$ sufficiently small proves (1). All constants multiplying $`\eta`$ here are absolute.
