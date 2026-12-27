# Choosing two pairs before the three blocks in Erdős 616

Cinna Davis and OpenAI Codex · 27 December 2026

Let $`T(r)`$ be the largest transversal number of an $`r`$-uniform family in which every nonempty subfamily spanning at most $`3r-3`$ points has a common point. A transversal is a set meeting every edge.

**Theorem.** For every integer $`r\ge3`$,
```math
 T(r)\le\left\lceil\frac{1500r}{7501}\right\rceil .
```

This is a partial result on [Erdős 616](https://www.erdosproblems.com/616). The construction with private extensions gives $`T(r)\ge1+\lfloor3r/16\rfloor`$. The gap is open. For example the upper bound here gives 3000 at rank 15002, compared with 3001 from $`\lceil2200r/11001\rceil`$ in the earlier project manuscript of December 26.

We first choose two actual pair intersections and only then choose the three blocks they should approximate. Each block pair lies in one of the original edges. This makes the common part of two new responses outside that edge available without a further loss on passing to the blocks. A third edge controls intersections larger than twice the avoidance budget. The last step compares two nearly complementary partitions in the same direction.

## 1. Intersection counts

Suppose that $`t\ge1`$ is an integer and that
```math
 \tau>t,\qquad r\le(5+1/1500)t .
```
Every set of at most $`t`$ points can be avoided by an edge. All minima and choices below make sense for infinite families too, since edges have fixed finite size and we only average over finite lists. Write $`AB`$ for $`A\cap B`$ and use $`+`$ between sets for disjoint union. Call a set of size $`t`$ a unit.

Pairs meet since $`2r\le3r-3`$. If three edges had empty intersection, their three pair intersections would be disjoint and nonempty, giving span at most $`3r-3`$. Thus every pair intersection is a transversal, and the least pair size $`m`$ exceeds $`t`$. Cover such an intersection by $`j=\lceil m/t\rceil`$ units in it. Adjoin an edge avoiding each unit. The common intersection is empty. Each added edge meets the first pair's union in at least $`2m-(m-t)=m+t`$ points. Counting incidences after the first at each point gives
```math
 0\lt (j-1)r-(j+1)m-jt+3.
```
For $`j\ge3`$ the right side is at most $`-(j-3)(j-3/2)t+(3-j)/2\le0`$ by $`2r\le11t+1`$ and $`m\ge(j-1)t+1`$. So $`j=2`$. Put
```math
 m=t+s,\quad r+2=5t+3s+\delta,\quad z=s+\delta .
```
Here $`s\ge1`$ and $`\delta\ge0`$ are integers. In particular
```math
 t\ge1500(3s+\delta-2)\ge1500z .
```

The excess of four edges with empty common intersection, their total size minus their union size, is at most $`r+2`$. If $`|ABC|\le t`$, adjoin an edge avoiding a unit of $`BC`$ containing $`ABC`$. The pair $`B,C`$ and this last edge contribute at least $`2m+t`$ to the excess. Consequently
```math
 |A\cap(B\cup C)|\le2t+z . \qquad (1)
```
For any pair intersection $`R`$ of size at most $`2t+u`$, $`u\ge\delta`$, and any edge $`H`$,
```math
 |R\setminus H|\le t+u . \qquad (2)
```
If $`|RH|\le t`$, use (1) at a defining edge and subtract its at least $`m`$ hits on $`H`$. Otherwise use the size of $`R`$.

### Lists of avoiding edges

For $`T=BC`$ of size $`m+x`$, $`0\le x\le2\delta`$, write $`V=B\cup C`$. Pack disjoint sets of size $`s+x`$ in $`T`$ avoiding at most $`2z`$ prescribed points, until another does not fit. For each take an edge $`E`$ avoiding the complement of that set in $`T`$. These entries are distinct, since all triples meet. The list length is $`N\ge(t-2z)/(s+x)`$. Write
```math
 l_E=s+x-|ET|,\qquad
 \lambda_E=l_E+(|EB|-m)+(|EC|-m).
```
Each of the last two increments plus $`l_E`$ is at most $`\delta`$ by (1) at the corresponding defining edge. Directly
```math
 |E\cap V|=2t+s-x+\lambda_E,\qquad
 |E\cap(V\setminus T)|=2t-2x+\lambda_E+l_E .
```
Two different entries $`E,F`$ are disjoint in $`T`$. Counting excess of $`B,C,E,F`$ and then using the mean of their sizes on $`V\setminus T`$ gives
```math
 |EF\setminus V|\le\delta+x-\lambda_E-\lambda_F,\qquad
 |EF|\le2t+\delta-x . \qquad (3)
```
For independent uniform entries including repeats the expected intersection outside $`V`$ is at most
```math
 \delta+x+(r-2t)/N\le\delta+3.01s+4.01x . \qquad (4)
```
On a repeat the exterior size is $`r-2t-s+x-\lambda_E`$, and $`(3t+3z)/(t-2z)\le3.01`$. The expectation is the sum of squared inclusion probabilities outside $`V`$. For two lists the expected intersection outside both defining unions is at most the mean of their bounds by $`2uv\le u^2+v^2`$. All decimals in the proof stand for exact rationals.

## 2. Comparing pair intersections

We use pairs $`R=EF`$ of size at most $`2t+z`$. If $`|R|>2t`$ we require an edge $`G`$ with
```math
 |RG|\ge t-100z,\qquad |EG|,|FG|\le m+2\delta . \qquad (5)
```
Write $`q(R)=2z`$ in this case and $`q(R)=0`$ otherwise.

**Complementary omissions.** Suppose $`|R|>2t`$. Take $`D,D'`$ avoiding disjoint units in $`R`$, respectively. Their intersection in $`R`$ has size at most $`z`$, and each has at least $`t-z`$ hits in $`R`$ by (2). For either $`A=E,F`$ we have $`|ADD'|\le t`$. Indeed otherwise $`|AD|,|AD'|>2t-2z`$. Then $`|AG\setminus D|\le3z`$ by (1) at $`A`$ if $`|AGD|\le t`$, and by $`|AG|\le m+2\delta`$ otherwise. The same holds for $`D'`$. This leaves at least $`t-106z>z`$ common hits in $`RG`$, impossible. In particular (1) applies at both $`E,F`$ to $`D,D'`$.

**Union estimate.** For two pairs satisfying the stated requirements,
```math
 |R\cup S|\le3t+3z+q(R)+q(S) . \qquad (6)
```
Write $`R=EF,S=IJ,\ u=2t-|R|,\ v=2t-|S|,\ d=t-|RS|`$. We must bound $`d-u-v`$. If $`d\le0`$ use $`u,v\ge-z`$. Call $`E`$ low if $`|ES|\le t`$, and use the same convention for $`F`$, testing $`I,J`$ against $`R`$. For low $`E`$, (1) at $`I`$ gives $`|EI\setminus S|\le v+z`$, and likewise at $`J`$. A low edge on each side gives $`m\le |RS|+u+v+2z`$ by counting their intersection. If only the first side has a low edge, say $`E`$, then $`|IR|>t`$ and $`IR\subseteq IE`$ give $`d\le v+z`$. The reversed case is identical.

If all four are high and $`d>0`$, take $`D`$ avoiding a unit in $`R`$ containing $`RS`$. By (2) we have $`|S\setminus(R\cup D)|\le d+z`$. Each of $`E,F`$ has more than $`d`$ points in $`S\setminus R`$, disjoint there. For $`u\ge0`$, (1) at $`E,F`$ bounds each one's hits in $`D\setminus R`$ by $`u+z`$. For $`u\lt 0`$, take $`D'`$ as in the preceding paragraph. The union of $`D,D'`$ misses at most $`2z`$ points of $`R`$ by (2) and the disjoint omissions. Subtracting their hits in $`R`$ from (1) at $`E,F`$ bounds each one's hits in $`D\setminus R`$ by $`u+3z`$. Thus
```math
 2d\le d+z+2(u+z+q(R)).
```
Average the resulting bound and its reverse to obtain (6). It remains valid with any sets $`B,B'`$ on the left if we add $`|B\setminus R|+|B'\setminus S|`$ on the right.

## 3. Choosing the two directions

Take a minimum pair $`A_1,A_2`$. Among edges meeting its intersection in at most $`s`$ points, choose $`A_3`$ minimizing the corresponding $`\lambda`$. By (3) two list entries give minimum at most $`\delta/2`$. With $`i,j,k`$ distinct put
```math
 |A_jA_k|=m+x_i,\quad p=\sum x_i\le\delta/2,\quad
 c_0=|A_1A_2A_3|\le s,\quad w=\delta+c_0-p .
```
Let $`U=\bigcup A_i`$ and $`G_i=(A_jA_k\setminus A_i)+(A_i\setminus(A_j\cup A_k))`$. These three sets and the common part partition $`U`$. For each $`i`$ make a list on $`A_j,A_k`$ with the packed sets avoiding the common part. Every entry $`D_i`$ misses it, so the four-edge bound gives $`|D_i\cap U|\le2t+w`$. Hence
```math
 |D_i\cap G_i|\le w+2x_i-l_{D_i}-\lambda_{D_i}.
```
On list 3, $`x_3=0`$ and $`\lambda_{D_3}\ge s-c_0+p\ge p`$ by minimization. In particular, for a choice from each list the sum of the three displayed sizes is at most $`3w+p\le3z`$. This bounds the triple intersection inside $`U`$.

### A signed average

For independent uniform entries write $`d_i=\mathbb E|D_i\cap G_i|`$ and let $`v_i`$ be the expected overlap outside $`U`$ of two independent draws on list $`i`$. Then
```math
 D=\sum d_i\le3w+p,\qquad
 V=\sum v_i\le3\delta+9.03s+4.01p .
```
On $`G_k`$ the inclusion probabilities $`f,g`$ of lists $`i,j`$ satisfy
```math
 \sum fg\ge m-d_i-d_j-(v_i+v_j)/2 .
```
Indeed, bound the overlap on $`G_i,G_j`$ separately and use (4) outside $`U`$. Sum $`f^2+g^2\ge2fg`$ on the three blocks and add back $`V`$. For the three pairs of independent draws, including repeats, the sum of their expected intersection sizes is at least $`6m-4D-V`$.

Now take an ordered **distinct** pair $`E_i,F_i`$ on each list independently, and write
```math
 R_i=E_iF_i,\quad u_i=2t-|R_i|,\quad
 x_{ij}=|E_iE_j|-t,\quad b_{ij}=|E_iE_j\setminus U|.
```
Write $`S=\sum u_i`$ and $`V_*=\sum_{i\lt j}(7.5x_{ij}+4b_{ij})`$. We can fix a choice with
```math
 49.5 S+V_*\le832\delta+1342s . \qquad (7)
```
Here are the details. For $`\alpha_i=1-1/N_i`$, removing the diagonal adds $`(r-2t)/N_i`$ to the signed deficit with weight $`\alpha_i`$. Consequently
```math
 \sum\alpha_i\mathbb E u_i
 \le4D+V-6s+3.01(3s+p)\le15\delta+24.06s.
```
We used $`w\le z-p`$. Each $`N_i\ge(t-s)/(s+x_i)\ge1499`$. Using $`u_i\ge-\delta`$ gives $`\mathbb E S\le15.02\delta+24.08s`$. The three $`E_i`$ remain independent uniform entries. Inside $`U`$ twice their pair sum equals the number of incidences minus the number of points hit once plus three times their triple intersection. Thus
```math
 \sum_{i\lt j}\mathbb E x_{ij}\le1.5w+1.5D+V\le9\delta+15.03s,
 \qquad \sum_{i\lt j}\mathbb E b_{ij}\le V\le5.005\delta+9.03s .
```
This proves (7) by averaging. In the special case $`s=1,\delta=0`$, each list has $`t`$ entries, $`D\le3`$, and $`V\le9`$ because a repeat has exterior size at most $`3t`$ and distinct entries are disjoint outside $`U`$. Hence $`\mathbb E S\le(15+3(3+1/t))/(1-1/t)\le24.02`$, the other two sums are at most 15 and 9, and we can replace the right side of (7) by 1337.5.

### Fitting the blocks to the pairs

Trim each $`R_i`$ to $`R_i^0`$ of size at most $`2t`$, deleting only excess. Set $`a_i=(u_i)_+`$ and $`n_i=\mathbf1_{u_i\lt 0}`$. By (7), $`S\le17\delta+28s`$, so every $`a_i\le30z`$. If $`n_i=1`$, either original defining edge $`A_j`$ of list $`i`$ gives (5). Indeed, $`|R_i\setminus(A_j\cup A_k)|\le1.5\delta`$ by (3) and $`|E_i A_k|\le m+\delta`$. Thus (6) applies to every pair of these intersections. It gives
```math
 |R_i^0R_j^0|\ge t-a_i-a_j-3z-2z(n_i+n_j) . \qquad (8)
```
Use the sizes of the trimmed sets and bound their union by the untrimmed one.

For indices $`i,j`$ choose disjoint units $`X,Y,Z`$ such that
```math
 S_i=X+Y\subset E_i,\qquad S_j=X+Z\subset E_j .
```
Let $`j_i=|S_i\setminus R_i^0|`$, likewise for $`j_j`$, and write
```math
 A=a_i+a_j,\quad J=j_i+j_j,\quad e=J-A,\quad
 b=|X\setminus U|,\quad n=n_i+n_j .
```
We can arrange $`e\le x_{ij}+2\delta,\ b\le b_{ij}`$ with the following additional bounds. Put $`y=|R_i^0R_j^0|`$.

* If $`y\ge t`$, take $`X`$ inside the common part. Give the remaining shared points to one side only and put all unshared points of both trimmed sets on their respective sides. This gives $`e=y-t`$.
* If $`y\lt t`$, take $`X`$ containing that common part inside $`E_iE_j`$. Put $`M=t-y`$. Each side $`l=i,j`$ would like $`(M-a_l)_+`$ more points from its own trimmed set in $`X`$ so that the rest fits in one unit. The available sets are disjoint and each is short of its request by at most $`\delta`$, by (2) for $`R_l`$ and the other edge. Satisfy as many requests as possible. Fill spare places from the two trimmed sets first. The total unsatisfied amount is at most $`\max(2\delta,M-A)`$. Indeed if the two available requests together exceed $`M`$, both requests are positive and the shortage is $`M-A`$. This amount of unsatisfied demand is exactly $`e`$ on keeping as much of each remaining trimmed set as fits. Also $`M-A\le x_{ij}+2\delta`$ since the two trimmed sets meet $`E_iE_j`$ in at least $`t-a_i-\delta,t-a_j-\delta`$ points.

All spare positions in $`Y,Z`$ can be filled inside the respective edges while avoiding each other, since $`r>5t`$. Reserve the desired points of both sides before filling. In both cases $`X`$ has at most $`\min(a_i,a_j)+\delta`$ points outside both trimmed sets, so
```math
 b\le \min(a_i,a_j)+3.5\delta . \qquad (9)
```
Here (3) bounds their combined size outside $`U`$ by $`2\delta+p`$.

For the remaining index $`k`$, the three trimmed sets have triple intersection at most $`3z+1.5\delta`$ by the block count and (3). Within $`R_j^0`$ compare its intersections with $`R_i^0,R_k^0`$ using (8). We obtain
```math
 y-t\le a_k+6z+1.5\delta+2z(n_j+n_k).
```
The indices $`i,j`$ can be interchanged.

### Selecting the two indices

We choose $`i,j`$ so that the number
```math
 B=24.75A+7.5e+4b+48n\delta
```
satisfies
```math
 \begin{array}{ll}
 B\le293\delta+448s &\text{if no pair was trimmed},
 \\ B\le338\delta+410s &\text{otherwise}.
 \end{array} \qquad (10)
```
For no trims, average over the three pairs of indices. As $`e\le x_{ij}+2\delta`$, the average is at most $`(49.5S+V_*)/3+15\delta`$. Use (7). For $`s=1,\delta=0`$ we have in fact $`B\le1337.5/3`$.

If exactly one was trimmed, restrict to pairs of indices containing it. Averaging over the two gives
```math
 \min B\le12.375(S+\delta)+V_*/2+63\delta .
```
Alternatively take the smaller $`a`$ of the two untrimmed choices. For this pair $`e\le a_k+7.5z`$ by the two cases for $`y`$, using the untrimmed index as $`j`$ above. Also $`b\le3.5\delta`$. Since the two untrimmed deficits sum to at most $`S+\delta`$, this gives
```math
 \min B\le16.125(S+\delta)+56.25z+62\delta .
```
Use weights $`43/76,33/76`$ on the two estimates. The coefficient of $`S`$ is 49.5 times the coefficient of $`V_*`$, so (7) gives (10).

If two or three were trimmed, use two of these. For two trims $`a_k\le19\delta+28s`$ and $`e\le a_k+9.5z`$. For three, $`e\le12z`$. In either case (9) gives (10). Relabel the selected indices 1 and 2, and the remaining one 3. We have
```math
 A\le19z,\quad J\le60z,\quad b\le13z .
```
Indeed $`J=A+e\le B/7.5`$ and we can use (9).

Every entry $`D_*`$ on list 3 satisfies
```math
 |(Y+Z)\setminus D_*|\le k_*=J+2\delta+6z+2b\le94z . \qquad (11)
```
Its intersection with $`X`$ has at most $`3z+b`$ points by the triple count for $`E_1,E_2,D_*`$. Also (2) gives it at least $`t-j_i-\delta`$ hits on each $`S_i`$ for $`i=1,2`$. Add these and subtract twice the hits on $`X`$.

## 4. Supporting both halves of a split

For each selected index $`i`$ put
```math
 b_i'=\max(j_i-a_i,j_i/2),\qquad
 P_i=2a_i+b_i'+s+(4+2n_i)\delta,
 \qquad C_i=4a_i+b_i'+6.01s+(12.02+10n_i)\delta .
```
Only for $`s=1,\delta=0`$ replace $`6.01s`$ in $`C_i`$ by 3.

For any partition $`S_i=P+Q`$ into units, we will choose one unit $`L_*`$ disjoint from $`S_i`$. For each half $`T=P,Q`$ there is a pair intersection $`R'`$ as in Section 2. Put
```math
 p'=|T\setminus R'|+q(R'),\qquad
 \ell'=|L_*\setminus R'|,\qquad c'=p'+\ell' .
```
We claim
```math
 c'\le C_i,\qquad p'+c'\le P_i+C_i . \qquad (12)
```
If $`Q\subseteq R_i^0`$ we may prescribe this as the forbidden half for the first response.

### Order of the choices

Write $`A_0=E_i,\ R=R_i^0,\ a=a_i,\ j=j_i`$. In particular $`S_i\subset A_0`$. Let $`j_P,j_Q`$ be the two halves' missing sizes in $`R`$ and orient so that $`j_Q\le j_P`$, possible also with a prescribed forbidden half. Choose $`H`$ avoiding a unit in $`R`$ containing $`Q\cap R`$, filling first from the $`j-a`$ points of $`R\setminus S_i`$. Write $`U_1=RH`$. By (2),
```math
 |U_1|=t-a-l,\quad 0\le l\le\delta,\qquad
 U_1\cap Q=\varnothing,\qquad |U_1\setminus P|\le (j_P-a)_+ .
```
Write $`\alpha=|A_0H|-m`$. For $`n_i=0`$, (1) at $`A_0`$ gives $`\alpha+l\le\delta`$. For $`n_i=1`$, use a temporary edge missing the other unit of $`R`$. It hits at least $`t-\delta`$ points of the unit forbidden to $`H`$. By the complementary omissions argument of Section 2, (1) applies at $`A_0`$ with these two edges, so $`\alpha\le2\delta`$.

Choose $`K`$ avoiding a unit in $`A_0H`$ containing $`U_1`$. Put
```math
 c=|A_0HK|\le s+\alpha,\qquad
 \beta=|A_0K|-m,\quad\gamma=|HK|-m,\qquad L=HK\setminus A_0 .
```
By (1) at $`A_0,H`$, both $`\beta,\gamma\le\delta`$ and $`c\ge s+\alpha+\beta-\delta`$. Thus $`|L|=m+\gamma-c\ge t-\alpha`$, and (1) at $`K`$ gives $`|L|\le t+\delta`$. Write $`U_2=RK`$, disjoint from $`U_1`$, and
```math
 x=|R\setminus(U_1+U_2)|\le a+2\delta .
```
If untrimmed then $`x\le a+2\delta-\alpha-\beta`$. Indeed $`|U_2|\ge t-a-\delta+\beta`$ by (1) at $`A_0`$ with $`F_i,K`$ when $`|U_2|\le t`$, and otherwise by $`\beta\le\delta`$.

Since $`L`$ lies outside $`S_i`$, take $`L_*`$ there retaining $`\min(t,|L|)`$ points of $`L`$. For prescribed $`Q\subset R`$, the actual response $`H`$ avoids $`Q`$ and has at least $`t-j-\delta`$ hits in $`P`$ and at least $`t-\alpha`$ hits in $`L_*`$.

### The new pairs

Make lists $`M,N`$ on $`(A_0,K),(A_0,H)`$ respectively with packed sets avoiding $`A_0HK`$. This excludes at most $`2z`$ points. Use one independent uniform draw from each list. Our two proposed supports are $`HM`$ for $`P+L_*`$ and $`KN`$ for $`Q+L_*`$.

First, their deficits on the direct halves satisfy
```math
 \begin{aligned}
 |P\setminus HM|&\le a+\delta+x+s+\beta+(j_P-a)_+
 \\ |Q\setminus KN|&\le a+\delta+x+s+\alpha+j_Q+l .
 \end{aligned} \qquad (13)
```
For the first, $`M`$ has at least $`t-a-\delta`$ hits in $`R`$ by (2). Of these at most $`s+\beta`$ are in $`U_2`$ and at most $`x`$ in neither part. Keep only $`P\cap U_1`$. For the second, $`N`$ has the same lower bound on $`R`$ and at most $`s+\alpha`$ in $`U_1`$. Again pay for the $`x`$ points in neither part. Since $`R\setminus U_1`$ contains $`Q\cap R`$, only $`j_Q+l`$ more points can be outside $`Q`$. Both $`(j_P-a)_+`$ and $`j_Q`$ are at most $`b_i'`$.

For the shared unit, set $`V_*=A_0\cup H\cup K`$ in this paragraph. Every entry hits $`V_*`$ in at most $`2t+c+\delta-\alpha-\beta-\gamma`$ points by the four-edge bound. Count the common hits of $`M,N`$ outside $`L`$.

* On $`R`$ pay $`x+2s+\alpha+\beta`$ by the two exclusions. On $`A_0\setminus R`$ pay at most $`a+s+\delta+(|MA_0|-m)`$ by (2).
* On $`H\setminus(A_0\cup K)`$ pay $`c+\delta-s-\alpha-\gamma-\lambda_M`$ by subtracting $`|M\cap(A_0\cup K)|`$ from the bound on $`V_*`$. On $`K\setminus(A_0\cup H)`$ use $`c+\delta-s-\beta-\gamma-\lambda_N`$. In particular $`\lambda_M`$ absorbs the increment $`|MA_0|-m`$ above.
* The expected cost outside $`V_*`$ is at most $`\delta+3.01s+2.005(\alpha+\beta)`$ by (4).

Since $`|MN|\ge t+s`$, the expected deficit on $`L_*`$ for **either** proposed support is bounded by the sum of these costs minus $`s`$ plus $`(|L|-t)_+`$. This is at most
```math
 x+a+5.01s+4\delta+4.005\alpha+2.005\beta ,          \qquad (14)
```
using $`2(c-\gamma)+(s+\gamma-c)_+\le2s+2\alpha`$.

In the untrimmed case the respective bounds in (13) are at most
```math
 2a+b_i'+s+3\delta-\alpha,\qquad
 2a+b_i'+s+4\delta-\alpha-\beta .
```
Use $`x\le a+2\delta-\alpha-\beta`$ also in (14). Adding gives for either support a mean total deficit at most $`4a+b_i'+6.01s+12.01\delta`$. For the trimmed case use $`x\le2\delta,\ a=0,\ \alpha\le2\delta`$. The direct bound is at most $`b_i'+s+6\delta`$ and adding (14) gives at most $`b_i'+6.01s+22.015\delta`$.

Select separately for each target an entry with total deficit at most its bound. If the intersection has size at most $`2t`$, these estimates imply (12), subject to the special case below.

### Oversized supports

Let $`H_0`$ be the response being paired with an entry and $`K_0`$ the other response. Write $`\rho=|A_0H_0|-m`$. On $`B_0=H_0\cap(A_0\cup K_0)`$ there are $`2m+\rho+\gamma-c`$ points. The entry hits at most $`c+\delta-s-\rho-\gamma`$ points of $`H_0`$ off $`B_0`$ by the private part estimate above. The entry misses the common $`c`$ points. This bounds the intersection by $`2t+z-c`$. If it exceeds $`2t`$, at most $`z-c\le2\delta`$ points of $`B_0`$ apart from the common part are missing. Also (5) holds with $`G=A_0`$, by (13) and $`P,Q\subset A_0`$ (recall $`j\le60z,a\le19z`$).

The appropriate $`U_1`$ or $`U_2`$ and $`L`$ are all in $`B_0`$ off the common part. The direct half misses its $`U`$ in at most $`a+b_i'+2\delta`$ points, since $`|P\setminus U_1|\le a+l+(j_P-a)_+`$ and $`|Q\setminus U_2|\le j_Q+x`$. Also $`|L_*\setminus L|\le2\delta`$. Paying the $`2\delta`$ missing points just once and the $`2z`$ surcharge gives
```math
 p'\le a+b_i'+2s+6\delta,\qquad c'\le a+b_i'+2s+8\delta .
```
Together these give (12), even if the direct cost alone exceeds $`P_i`$.

### The case $`s=1,\delta=0`$

We include the repeated-point argument of Hu and collaborators. At any minimum pair $`B,C`$, choose one companion per point of $`BC`$ meeting that pair intersection only there. Each meets both edges in $`m`$ points, and their parts off $`B\cup C`$ are disjoint by (3). Let $`W`$ be the set of points occurring in two or more companions. It lies in $`B\triangle C`$.

Every edge $`D`$ has at least $`t`$ hits in $`W`$. Otherwise choose an edge avoiding $`DW`$. It must meet two companions in a common point, giving $`w_0\in W\setminus D`$. Take $`G`$ avoiding $`DW`$ and $`w_0`$. For $`p_0=|DG|`$ the traces of the $`t+1`$ companions in $`DG`$ are disjoint, each of size at least $`\min(t+1,p_0-t)`$ by (1). Thus $`p_0\ge(t+1)\min(t+1,p_0-t)`$. Since $`p_0\le5t+1<(t+1)^2`$, this forces $`p_0=t+1`$ and all traces are singletons. The same companions now belong to a list at $`D,G`$, so $`W\subset D\triangle G`$, contradicting the choice of $`w_0`$.

In particular every edge has at least $`t`$ hits on the symmetric difference of any minimum pair. Here $`c=1`$ and $`\alpha=\beta=\gamma=0`$. Consider $`H,M`$ as distinct companions at $`A_0,K`$. They meet only on the two sides of $`A_0\triangle K`$. Let their common counts on the two sides be $`u,v`$, respectively. The symmetric difference bound at $`A_0,H`$ with edge $`M`$ gives $`m+v-u\ge t`$. But $`u\ge|M\cap U_1|\ge t-2a-1`$ by the counting for (13), so $`v=|M\cap L|\ge t-2a-2`$. Interchange $`H,K`$ and use $`N,U_2`$ for the other support. Since $`|L|=t`$, the deficit on $`L_*`$ is at most $`2a+2`$. Neither support is oversized by (3). Together with (13) this proves (12) with the stated replacement.

## 5. Two comparisons between splits

Write
```math
 W_c=C_1+C_2,\quad W_p=P_1+P_2,\quad \eta=W_c+3z,
 \qquad g_i=2C_i+C_j+P_j+6z\quad(\{i,j\}=\{1,2\}).
```
We have $`g_i\le2\eta`$. For $`I\subseteq X,J_0\subseteq Y`$ of equal size use the partition
```math
 (X\setminus I)+J_0,\qquad I+(Y\setminus J_0)
```
of $`S_1`$. Fix one completion $`L_*`$ from Section 4. Write $`D_Z=Z\setminus L_*, E_Z=L_*\setminus Z`$ and $`d_Z=|D_Z|=|E_Z|`$. Define $`D_Y,E_Y,d_Y`$ similarly for $`I_0\subseteq X,N\subseteq Z`$ of equal size in direction 2. Both exterior sets lie outside $`K_*=X+Y+Z`$.

For $`I_0\subseteq I`$, compare the second target of direction 1 with the first target of direction 2. Their union contains all of $`X`$, all but $`|J_0\cap D_Y|`$ points of $`Y`$, and $`t-d_Z+|N\cap D_Z|`$ points of $`Z`$. Counting also the exterior, (6) and (12) give
```math
 |N\cap D_Z|-|J_0\cap D_Y|+d_Y-|E_Y\cap E_Z|\le\eta . \qquad (15)
```
When $`I_0=I`$ we also have the exchanged inequality, so $`|d_Y-d_Z|\le2\eta`$. Comparing the second target in direction 2 with $`S_1`$ gives
```math
 d_Y\le |N|+C_2+j_1+2n_1z+3z . \qquad (16)
```
Indeed their union has size $`3t-|N|+d_Y`$ and the initial pair costs at most $`j_1+2n_1z`$.

Now retain just $`\widehat L=L_*\cap R'`$ for the completion of the first half of direction 2, with its support from (12). Write $`\widehat D=Y\setminus\widehat L,\ \widehat E=\widehat L\setminus Y,\ f=|\widehat E|`$, so that $`|\widehat D|=f+\ell'`$. As in (15), with this smaller completion, (6) gives
```math
 |N\cap D_Z|-|J_0\cap\widehat D|+f-|\widehat E\cap E_Z|
 \le C_1+p'+3z . \qquad (17)
```

For fixed $`I`$ of size $`b_0\le h=\lfloor t/2\rfloor`$ take two disjoint second arguments $`J_1,J_2`$ of that size. Write $`D_1,D_2`$ for the two missing sets in $`Z`$, with sizes $`d_1,d_2`$. For any $`b_0`$-set $`N`$ in $`Z`$ use the same smaller completion in (17) for both, with $`I_0=I`$. This gives
```math
 \sum_{\nu=1}^2|N\cap D_\nu|
 \le f+\ell'+2(C_1+p'+3z)-\sum_{\nu=1}^2(f-d_\nu)_+
 \le \min(d_1,d_2)+g_1 . \qquad (18)
```
Use $`2p'+\ell'\le P_2+C_2`$. If $`N`$ can contain their union, both sizes are at most $`g_1`$. Otherwise choose $`N`$ inside their union, giving both sizes at least $`b_0-g_1`$. Thus the size for **each** split in direction $`i`$ satisfies
```math
 d\le g_i\quad\text{or}\quad d\ge b_0-g_i . \qquad (19)
```

### Ruling out the second branch at half size

Set $`a_*=\lfloor t/3\rfloor`$ and
```math
 c_i=2W_c+P_j+j_i+2n_i z+9z,\qquad
 M_*=4.5W_c+W_p+2J+4b+24s+(29+n)\delta .
```
We verify in Section 7 that $`a_*>M_*`$. Here are consequences used below:
```math
 h>6\eta,\qquad
 h>\min_i(g_i+2c_i+2C_i+3z)+3,\qquad
 a_*>g_1+g_2+\eta+2k_*+\delta .                    \qquad (20)
```
Indeed $`h\ge1.5a_*-0.5`$. The average in the middle comparison is $`6.5W_c+1.5W_p+J+2nz+27z`$, at most $`1.5M_*-5z`$ since $`n\le2`$. For the last one subtract its right side from $`M_*`$ to get $`W_c/2-3s+(n-3)\delta\ge0`$.

Suppose that some split of size $`h`$ has $`d>g_i`$. Then there is such a split in either direction with the same first argument, since a switch costs at most $`2\eta`$ by (15), while $`h>6\eta`$. Use the direction minimizing the middle expression in (20), renamed 1. Write $`I,J_0`$ for the arguments of its split. Set $`b_1=\lfloor c_1\rfloor+1`$, and take another split of the **same direction**, with $`h`$-sets $`I',J'`$ satisfying
```math
 |I\cap I'|=b_1,\quad J_0\cap J'=\varnothing .
```
Write $`D,D'`$ for their missing sets in $`Z`$. Their second halves intersect in $`b_1+t-2h`$ points, and their completions lie off $`X+Y`$. The two completed targets have size $`2t`$ each. Applying (6) to their union shows that the two completions differ by at most $`b_1+1+2C_1+3z`$ points in either direction. Consequently
```math
 |D\cap D'|\ge h-g_1-b_1-1-2C_1-3z\ge b_1
```
by (19) and (20). This comparison needs the large alternative only for the first split.

Choose $`N`$ of size $`b_1`$ in that intersection and use $`I_0=I\cap I'`$. By (17) each of $`J_0,J'`$ meets the **same** $`\widehat D`$ in at least $`b_1-C_1-p'-3z`$ points. By (16), $`|\widehat D|\le b_1+C_2+j_1+2n_1z+3z+\ell'`$. Adding and using disjointness gives
```math
 b_1\le2C_1+C_2+2p'+\ell'+j_1+2n_1z+9z\le c_1,
```
which contradicts the choice of $`b_1`$.

For a smaller exchange in direction 1, extend $`I`$ to an $`h`$-set in direction 2 and choose $`N`$ of size $`h`$ minimizing $`|N\cap D_Z|`$. The exchanged (15) yields $`\min(d_Z,t-h)\le\eta+g_2`$. Use (20) and then (19). We obtain, in either direction,
```math
 d\le g_i\quad\text{if}\quad g_1+g_2+\eta\lt b_0\le h .       \qquad (21)
```
All these arguments allow any prescribed choices of the completions from Section 4.

## 6. Four edges

Choose $`a_*`$-sets $`W\subset X,J_0\subset Y,N\subset Z`$ so that
```math
 W+(Y\setminus J_0)\subseteq R_1^0,\qquad
 W+(Z\setminus N)\subseteq R_2^0 .
```
At least $`t-J`$ points are available in $`X`$ and the missing points fit in $`J_0,N`$ by Section 3. Take these units as the prescribed forbidden halves and keep the actual responses $`H_1,H_2`$ from Section 4. Write $`d_1,d_2`$ for the missing sizes of these completions, $`O=E_Z\cap E_Y,\ o=|O|`$ and $`o_i=|H_i\cap O|`$. By (21) and by adding (15) in both directions,
```math
 d_1+d_2-o\le\eta+(g_1+g_2)/2 .                       \qquad (22)
```
The actual response hits at least $`t-j_i-\delta`$ points in the other half, and at least $`t-(1+n_i)\delta`$ in the completion. In counting hits in $`K_*\setminus W`$ we can deduct the $`d_i`$ exterior points but restore those in $`O`$ that the response missed. Thus
```math
 |H_i\cap(K_*\setminus W)|\ge2t-j_i-(2+n_i)\delta-d_i+o-o_i . \qquad (23)
```

Take $`D_*`$ on list 3 with $`|D_*H_1\setminus U|\le\sqrt{3.01zr}`$. This is possible by Cauchy–Schwarz applied to the inclusion probabilities off $`U`$, since (4) gives $`v_3\le3.01z`$. Put
```math
 B_*=D_*H_1H_2\cap(X\setminus W),\quad
 w_*=|B_*|,\qquad v=|D_*H_1H_2\setminus K_*| .
```
Then $`v+w_*\lt a_*`$. The two parts inside $`U`$ are disjoint and off $`Y+Z`$. By (3), $`|(Y+Z)\setminus U|\le J+2.5\delta`$, so (11) and $`|D_*\cap U|\le2t+z`$ give
```math
 v+w_*\le\sqrt{3.01zr}+z+k_*+J+2.5\delta
 \le0.101t+157.5z\lt a_* .
```
Take $`F`$ avoiding $`J_0,N,B_*`$, the $`v`$ exterior triple points and $`a_*-v-w_*`$ points of $`W`$. This uses $`3a_*\le t`$ points and avoids the whole triple intersection of $`D_*,H_1,H_2`$.

### Testing the last edge

Every edge hits $`Y+Z`$ in at least $`t-2k_*-\delta`$ points by applying (2) to two distinct entries of list 3 and using (3), (11). Also each edge hits $`S_i`$ in at least $`t-j_i-\delta`$. Since $`F`$ misses at least $`a_*`$ points of each of $`Y,Z`$, it hits every unit $`X,Y,Z`$ at least $`a_*-2k_*-\delta`$ times.

Choose the direction minimizing $`C_i+g_i`$, say 1. Write $`x\le y`$ for the two counts of $`F`$ on $`X,Y`$ in increasing order and put $`b_0=\min(h,x)`$. By (20), (21) applies. Exchange $`b_0`$ hits of the lower unit for $`b_0`$ points with as few hits as possible on the other side. The resulting half with the unexchanged part of the lower unit, together with its completion, is missed by $`F`$ on at most $`t+C_1+\delta`$ points by (2) and (12). Indeed the extra allowance of $`z`$ in (2) for an oversized support is paid by $`q(R')`$. Hence
```math
 x-b_0+(y+b_0-t)_+ + |F\cap Z|\ge t-C_1-\delta-g_1.
```
If $`y+b_0\lt t`$ then $`x=b_0`$, since $`x>h`$ would give $`y+h\ge t`$. This would imply $`a_*\le C_1+\delta+g_1`$, contrary to (20) and $`C_1\le\eta`$. We have proved
```math
 |F\cap K_*|\ge2t-\min_i(C_i+g_i)-\delta .              \qquad (24)
```

Count excess in $`K_*\setminus W`$. Use (23), at least $`2t-k_*+w_*`$ hits of $`D_*`$ by (11), and (24) less at most $`v+w_*`$ hits on $`W`$. Subtract $`3t-a_*`$. Off $`K_*`$ there are at least $`o_1+o_2-o`$ repeated hits on $`O`$ and one more for every exterior triple point, even on $`O`$. Comparing to $`r+2`$ gives
```math
 \begin{aligned}
 a_*&\le k_*+3s+(6+n)\delta+J+d_1+d_2-o+\min_i(C_i+g_i)
 \\ &\le k_*+3s+(6+n)\delta+J+\eta+g_1+g_2+W_c/2
 \\ &=4.5W_c+W_p+2J+2b+24s+(29+n)\delta\le M_* .
 \end{aligned}
```
Here we used (22) and bounded the minimum by the mean. This contradicts the estimate below.

## 7. Arithmetic

From $`b_i'\le j_i-a_i/2`$ and $`e=J-A`$,
```math
 W_p\le2.5A+e+2s+(8+2n)\delta,\qquad
 W_c\le4.5A+e+12.02s+(24.04+10n)\delta .
```
For $`s=1,\delta=0`$ replace $`12.02s`$ by 6. Substitution gives
```math
 M_*\le B+80.09s+160.18\delta ,
```
with $`80.09s`$ reduced to 53 in that special case. We check $`a_*>M_*`$.

* For $`s=1,\delta=0`$, $`M_*\le1337.5/3+53\lt 500`$.
* If at least one pair was trimmed, (10) gives $`M_*\le498.18\delta+490.09s\lt 500z`$.
* Otherwise $`M_*\le453.18\delta+528.09s`$. For $`s\le\delta`$ this is less than $`500z`$. In the remaining case $`s\ge2`$ we have $`3s+\delta-2\ge z+s`$, so $`M_*\lt 500(3s+\delta-2)`$.

In every case $`a_*=\lfloor t/3\rfloor\ge500(3s+\delta-2)`$, as needed. This finishes the contradiction. Substituting $`t=\lceil1500r/7501\rceil`$ proves the theorem.

## Sources and scope

The starting pair argument and the construction are due to [Erdős, Hajnal and Tuza](https://doi.org/10.1016/0097-3165%2891%2990074-Q). See also the [working report](https://erdosproblemaday.com/report/616). The proof uses the [lists](https://itsdavis.com/solved-conjectures/results/erdos-616-local-transversals/linear-errors/) and [split comparisons](https://itsdavis.com/solved-conjectures/results/erdos-616-local-transversals/split-symmetry/) developed in this project, [López's use of pairs and nested exchanges](https://github.com/Javilop/erdos-616-local-transversals/blob/07da9a8fb6502ae5384d63bab404ec592ed3eb09/paper.tex), [Roldan's four-edge argument](https://github.com/nanolabs-studio/erdos-616-series-and-bound) and [Montero's joint estimate](https://github.com/mocca95/erdos-616-local-transversals/blob/bf87b12f115e7ef9b7fd73c0acf55764f4fd7364/paper.tex). The special case in Section 4 uses [Hu and collaborators' repeated-point and balance arguments](https://github.com/Kepler16f/AI4Math-Exploration/blob/586ac79fe5cbe2a26711331d64dd3935dd4c25bf/combinatorics/erdos-616-rank-36/paper/Progress.md), building on [Stone's geometry](https://github.com/blakestone-x/math/blob/c55d7dc701827bb354f943cb1dbac4375e5cbfb1/Erdos-616-rank-26/geometry.md).

The unpublished December 26 project notes by Davis and Codex introduced the adaptive second omission, the minimizing third edge, the corrected second support deficit, a union estimate, partial completions in two directions, and the exterior count and last test in Section 6. The present proof includes those arguments with the changes described in the introduction. It does not require the earlier manuscript as an input. The conditional result with exceptional edges and the examples from its independent review are separate. No proof assistant was used here. The numerical checks are supplementary.
