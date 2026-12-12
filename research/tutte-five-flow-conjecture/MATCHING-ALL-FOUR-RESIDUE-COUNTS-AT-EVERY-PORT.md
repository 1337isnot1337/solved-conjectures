# Matching all four residue counts at every port of an eleven-cut

Consider a cyclic eleven-edge cut of a smallest cubic five-flow counterexample with no cyclic cut of size at most nine. For some even $`N\le6{,}983{,}120`$, there are $`N`$ actual normalized capped flows on each shore with the same number of ones, twos, threes and fours at every labeled cut edge. Matching equal residues constructs a cover of the original graph carrying a nowhere-zero five-flow. On every copy of either cut-open shore the physical representative currents have total 25. One-copy gluing in the original graph remains open. [Allowed caps and normalization](COMMON-MEAN-CURRENTS-ACROSS-ELEVEN-PORT-CAP-SECTIONS.md). [Agreement of total currents at all large powers on leafless shores](ALL-LARGE-POWERS-OF-THE-ELEVEN-PORT-CONTRACTION.md).

## A five-port identity inside each actual cap

Orient the cut edges from the first shore to the second and use these directions on both boundary tuples. Reversing all currents if necessary identifies either tuple with the outward convention. In an allowed cap, four disjoint pairs have opposite values and a triple sums to zero. Draw a flow uniformly among the capped shore flows having repeated value one at the triple. This set is nonempty by cap extension and scalar normalization. At a fixed physical port let $`p_j`$ be the probability of the representative $`j`$. On **every** port,
```math
                 p_1+2p_2=2p_3+p_4.                                  \tag{HC1}
```
Thus the integer representatives $`1,2,-2,-1`$ have zero expectation at each port.

To see this on the triple, install the four wires and keep the three terminals open. Its extension count on nonzero balanced triples is constant. Indeed inclusion–exclusion on ordinary zero edges expresses the count as an integer combination of constraints that the terminal sum on each block of a partition vanish. Singletons give zero and the only remaining partition is the whole triple. The three possible exceptional positions thus have equal counts. At a triple port $`p_1=2/3,p_3=1/3`$. [Partition expansion and three-port identity](COMPATIBLE-PARTIAL-FLOWS-ON-EVERY-MARKED-CUT-BLOCK.md).

For a paired port, keep its whole pair open as well. Write the five outward values as $`(t_1,t_2,t_3,x,-x)`$, with triple a permutation of $`(1,1,3)`$. Inclusion–exclusion leaves only partitions into five or into two plus three. On a balanced five-tuple the latter constraint is exactly opposition on its two-label block. No two $`t_i`$ are opposite and the two last ports are always opposite. Hence the count is
```math
 A+\sum_{i=1}^3\big(a_i\boldsymbol 1_{t_i+x=0}
                         +b_i\boldsymbol 1_{t_i-x=0}\big)
```
for fixed integer coefficients. Every qualifying assignment extends uniquely through the wire and cap vertex. Write $`h`$ for the exceptional position and $`a=\sum_i a_i,b=\sum_i b_i`$. In order $`x=1,2,3,4`$ the counts at fixed $`h`$ are
```math
 A+b-b_h,\qquad A+a_h,\qquad A+b_h,\qquad A+a-a_h .
```
The row total and its even part are independent of $`h`$. Summing over $`h`$ gives $`3A+2b,3A+a,3A+b,3A+2a`$. These four numbers satisfy HC1, proving it for any paired port.

## The histogram of two normalized copies

Put $`S=\{i:f_i\text{ is even}\}`$ and $`T=\{i:f_i\ge3\}`$ for a baseline $`f`$. Take the two normalized flows $`f,[2f]_5`$. At each port their counts in bins one through four are
```math
       (1-\boldsymbol 1_S,\ 1-\boldsymbol 1_T,
                     \ \boldsymbol 1_T,\ \boldsymbol 1_S).             \tag{HC2}
```
Write $`s_i=\Pr(i\in S)`$ and $`t_i=\Pr(i\in T)`$. Identity HC1 is equivalent to $`3t_i=1+s_i`$. The expected four-bin histogram in HC2 is therefore an affine function of the single coordinate $`s_i`$.

Partition the labels into groups of sizes three, three and five so that a forbidden leaf pair on either shore crosses groups. This is possible for the at most two forbidden pairs. Match within groups with respectively one, one and two pairs, putting each leftover label in the triple. Every resulting cap is allowed. The two $`s_i`$ on each pair sum to one, and the triple entries vanish. The convex hulls of these cap means on the two shores intersect. For any linear weight sort a group of size $`2k+1`$ in decreasing order. Pair the highest $`2k`$ labels consecutively on the first shore and the lowest $`2k`$ consecutively on the second. The first mean contributes at least the sum of the even-ranked weights and the second at most that sum. Add over the three groups to exclude strict separation. [Three-group cap separation](TWO-COPY-HISTOGRAMS-AND-ODD-BLOCK-CAPS.md#prescribe-the-three-groups-before-selecting-any-flow).

Since $`3t_i=1+s_i`$ on either shore, a common $`s`$ also gives a common $`t`$. Thus the convex hulls of the actual two-set indicators $`(\boldsymbol 1_S,\boldsymbol 1_T)`$ intersect. Clearing rational denominators in this intersection gives exactly matching residue histograms by HC2.

## A uniform sheet bound

Use two normalization rows for convex combinations, and opposite signs for the indicator columns on the two shores. In the three groups the numbers of $`S`$-entries are always $`1,1,2`$, and over all eleven ports the number of $`T`$-entries is five. Regard the coordinate rows as four groups of sizes $`3,3,5,11`$. At a vertex of the intersection feasibility system the $`r`$ positive columns are independent and $`r\le2+2+2+4+10=20`$. Their least common denominator $`m`$ divides every nonzero maximal minor on these columns by Cramer's rule.

For these four row groups subtract respectively $`1/3,1/3,2/5,5/11`$ times the difference of the normalization rows from each row in the group. This leaves maximal minors containing both normalization rows unchanged. The centered $`S,T`$ portions have squared column norms $`P=38/15`$ and $`Q=30/11`$. Multiply the $`S`$ rows by $`\sqrt{\alpha}`$ and the $`T`$ rows by $`\sqrt{\beta}`$, with $`\alpha=4/P`$ and $`\beta=5/Q`$. Each transformed column has squared norm ten including its single nonzero normalization entry.

Delete one coordinate row from each group. Summation in each centered group gives zero, so the remaining rows still span. For each of the $`3\cdot3\cdot5\cdot11=495`$ deletion choices, choose a nonzero maximal minor containing both normalization rows. A minor omitting $`d_j`$ rows in group $`j`$ can be chosen by at most $`\prod_j d_j`$ deletions. Here $`d_j\ge1`$ for a chosen minor and $`\sum_jd_j=24-r`$. Its squared determinant after scaling is at least $`m^2\alpha^{11-d_1-d_2-d_3}\beta^{11-d_4}`$. Sum over deletions, weighting each chosen squared minor by $`1/\prod_jd_j`$ so that no minor contributes more than its squared determinant once. Cauchy–Binet bounds the sum by the Gram determinant and Hadamard bounds the latter by $`10^r`$. Hence
```math
 m^2\le\frac{10^r}{495}
 \max_d\frac{\prod_jd_j}{\alpha^{11-d_1-d_2-d_3}\beta^{11-d_4}}.    \tag{HC3}
```
Decreasing any $`d_j\ge2`$ by one and increasing $`r`$ by one increases the expression on the right for that tuple. Its factor of increase is $`(10/\alpha)(d_j-1)/d_j`$ or $`(10/\beta)(d_j-1)/d_j`$, each greater than one. At $`r=20`$ all four omissions equal one. We obtain
```math
 m\le\frac{10^{10}}{\sqrt{495}\,\alpha^4\beta^5}<3{,}491{,}561 .
```
Clearing the weights yields $`m`$ baselines per shore. Each contributes two normalized flows, giving the claimed $`N=2m`$.

Take these copies of each physical shore and at every cut label match the two lists of copies by equal residues. Each such matching is a bijection over that edge, so the resulting graph is a finite cover locally bijective at every vertex. Conservation survives on each copy and every joined edge has nonzero current. Any connected component is itself a cover of the connected base and retains the stated normalization on each shore copy. In the hypothetical counterexample any component has sheet number at least two. Synchronizing the permutations used on different labels to give a one-sheeted match remains open.
