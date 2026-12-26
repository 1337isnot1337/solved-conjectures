# Extending the prescribed-domain fan gain to five incident shared edges

OpenAI Codex and Cinna Davis, 26 December 2026 UTC.

This modifies the [six-list proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/six.md) and uses the conditioning and notation in the [five-list proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/five.md). It concerns Vamshi Jandhyala’s gain at https://hexagonmath.org/pdf/2612.03499v1#page=6 and the obstruction described at https://hexagonmath.org/pdf/2612.03499v1#page=16 .

**Theorem.** On a triangle-free base fix any maximum colorable domain P. It suffices that at every vertex x, either $|L_x|\le6$ or **at most five edges of P** incident to x have two or more common list colors. Some proper coloring of P admits an allowed set T of gain at least $|D|$. The second alternative imposes no list-size restriction. One can even use any inclusion-maximal colorable domain. Indeed delete all base edges outside P. For every coloring of P, no deleted edge has a common missing color, by maximality. The fans and conflicts only use P and are unchanged. The proof below only uses $a+m\le5$ whenever $a>0$, which follows because all active edges and all marked edges are distinct incidences in P with two common colors and use distinct representatives outside the missing set.

This is a certificate result. For prior work on the separate numerical covering inequality see Gregory Puleo, https://arxiv.org/pdf/1308.2211v3#page=4 and https://arxiv.org/pdf/1308.2211v3#page=10 .

## Effective holes and charges

Retain the weighted conflict bound with $f$ from the six-list proof, unchanged. We modify the transfer of credits before proving the local bounds. Fix all colors off a star and all inactive assignments as before. With $a>0$ let $A_e$ be the possible choices on an active row e in this system, and let $V=\bigcup_e A_e$. Call the $r=|V|-a$ missing colors of V effective holes. The other missing colors, outside V, are permanently missing in this conditioning. Each color of V can be missing, and $r\ge1$. In fact all missing colors outside V are fixed even before fixing the inactive assignments, by the star factorization. Each nonempty set of rows has a union strictly larger than its size, since any one of its choices can be left missing.

Ignore a mark at x if its witness set $I_{xy}=R_x\cap R_y^-$ contains a permanently missing color at x. Such a mark is always hit and never a conflict. Thus b is unchanged and the new $m=b+c$ counts only retained marks. The number m and the witness sets remain fixed under the conditioning. This applies separately at the two ends. As before there are no marks at $a=0$.

When $r\ge2$ give credit 3 per retained hit. When $r=1$ use the same $(w,p)$ table as in the six-list proof, with frequencies of the unique effective hole in place of frequencies of the unique missing color. First prices are charged on D as follows. At x hold the assigned color i of $e=xy$ fixed, and write $J_x=R_x^-$ for the fan with insertion along e omitted. Use the smaller star on $J_x$, with h active rows, excluding e. Charge p at x only if $h>0$, the smaller star has one effective hole q, and
```math
 U_y\cap J_x=\{q\}.
```
The table uses h, degree $d_x-1$ and the effective-hole frequency in this smaller star. If at the original star $r\ge2$, the first price is always zero. Indeed, in order for the smaller star to have only one effective hole, each other original effective hole must now be permanently missing. Any other row having such a hole as a choice would be reached in the smaller star, making this hole effective. Therefore each of those other holes is a choice of e, belongs to $U_y$, and is in $J_x$. This violates the singleton condition.

For the second cost at y, in the usual conditioning also fix the representative i of an active row $e=yx$. Let N count the assignments in this class and K those with $e\in D$. Every such class has $K>0$, since a chain reaching i can free the preceding color while keeping e fixed. Write $J_y=R_y^-$, the set of colors that can be missing with e fixed. This identification follows by the star argument applied with i occupied, and it is unaffected by fixing the original inactive assignments. Call the class eligible if
```math
 A_e\cap J_y=\{q\}
```
for a single color q. In this case K counts exactly the assignments missing q at y. Write $z=(N-K)/K$ and $Q(z)=\max(3z,7z-4,17z-24)$. Charge $KQ(z)$ in an eligible class and $3(N-K)$ otherwise. In particular this changes the old second cost for some wide rows.

To verify transfer, keep the y conditioning and $e=i$ fixed. The data of the smaller star at x are fixed since the base is triangle-free. In particular $U_x,J_x,J_y$ are fixed. Let C count assignments with e contributing a retained hit at x. In any such assignment e is inactive at x, $U_y\cap J_x$ is empty, and the smaller star at x has the same active system as the actual star. If the credit is at most three, the second cost already suffices. Otherwise the smaller star at x has a single effective hole q. Since the mark was retained, $`U_x\cap J_y=\{q\}`$ in every C assignment. Indeed any other member would be permanently missing at x. Now $A_e\cap J_y=U_x\cap J_y$, since i is excluded from $J_y$. Thus the class is eligible.

Let $K'$ count the K assignments in which $`U_y\cap J_x=\{q\}`$. The same switching argument as in the six-list proof gives $CK\le K'(N-K)$. Given a C assignment and a K assignment, switch the alternating path starting at q between their two matchings at y. Its other end is a color missing in the first assignment, so lies outside $J_x$. The path avoids the common edge assignment $e=i$. The resulting first assignment counts toward $K'$, while the second uses q and hence lies outside D for e by eligibility. The same path exchange recovers the inputs. Since $wz\le Q(z)+p$, we get $wC\le KQ(z)+pK'$, with the case $N=K$ immediate. The smaller star data used in this inequality give precisely the allowed price at x. Summing and removing the conditionings proves the required credit bound.

## At least two effective holes

Here no first prices are charged. We first record a counting observation about a system of j active rows. For any possible missing color q, the number of assignments is at most $2^j$ times the number missing q. In an assignment using q, choose a shortest insertion path from a hole to q, and shift representatives along this path. Record the subset of rows shifted and the resulting assignment missing q. For an assignment already missing q use the empty subset.

This is injective. In the resulting assignment draw an arc from a shifted row to another shifted row if the latter's new representative is a choice of the former. Consecutive rows of the path in forward order give arcs in this order. A backward arc would let a later row use an earlier new representative, shortening the original path. Thus the order is uniquely recovered, and each old representative is the next new one, ending in q. If every assignment has at least two rows meeting the holes, a shortest path cannot involve all j rows, since only its first row can meet any original hole. In that case the factor improves to $2^j-1$.

In a class with e fixed at most $a-1$ rows can vary in the smaller active system. Apply the observation there to the eligible q, treating a permanently missing q as automatic. Hence $z\le2^{a-1}-1$. For $a=2,3,4,5$ the second costs in aggregate are at most
```math
 3,\quad 9,\quad 95/7,\quad 17
```
respectively times the sum of $a-d$ over the assignments, by substitution in Q. For one row there is no cost and the old argument applies, since each retained mark has a witness missing at least half the time.

Assume now that $a\ge2$. If there is any single assignment ($d=1$), let e be its unique row meeting a hole. All r holes in that assignment are private to e. The other rows have union exactly the a used colors, since the second insertion needs the representative of e. Removing e therefore leaves a system on a colors with $a-1$ rows and one hole. Each of its assignments extends by assigning e any of the r private colors, giving degree $1+d'$ for its smaller degree $d'$, and possibly also by assigning e the smaller hole, giving degree one. The smaller system has strict unions and every color can be missing by Hall's theorem. The mean degree bound from the one-hole assignment graph gives
```math
 \mathbb E d\ \ge\ 1+\frac r{r+1}(2-2/a).
```
Without singles use $d\ge2$. Thus for $a=4,5$ the mean is at least two. For four rows $m\le1$, so the mean f is at least 30, exceeding $2(95/7)$. For five rows it is at least 60, exceeding $3\cdot17$.

For three rows and $m\le1$ the mean is at least $17/9$, which suffices directly. Suppose $m=2$. Without singles the expected f plus credits is at least $33\mathbb E c\ge66/7$ by the strengthened counting observation on the three rows. This covers the cost of at most nine. With singles, the smaller two-row system above has M assignments with $L_1,L_2$ occurrences of degrees one and two. The triples $(M,L_1,L_2)$ are $(3,2,1),(4,2,2),(6,0,6)$ according as zero, one or two of the rows contain all three colors. There are at most M singles in the original system, each losing at most 24 including costs. Each mark is hit on at least r nonsingles. Indeed a witness in the smaller system can be left missing for r extensions, while a private witness is missing on $(r-1)M\ge r$ such extensions. Each hit on a nonsingle adds 33. The net is at least
```math
 r(30L_2-9L_1+66)-24M>0
```
in all three cases.

For two rows without singles each mark is hit at least a third of the time by the strengthened observation. There is no cost, and only $m=3$ needs attention. Its initial value is $-9$ and each hit adds at least 12. With singles the smaller system has two assignments. There are $2r$ nonsingles of degree two and at most two singles. Again each mark is hit on at least r nonsingles. For $m=3$ this gives at least $-18r-24+36r>0$. For $m=2$ the doubles start at zero, their hits add 33 each, and the singles lose at most nine each. For $m\le1$ the doubles give at least 30 each against a loss of at most three per single.

## One effective hole

Discard permanently missing colors for the local calculation. They lie in none of the row sets or retained witness sets. On holding a row fixed they still lie in none of the other row sets. All active rows left in the smaller fan are reached from the original effective hole. Thus when $h>0$ the original one-hole calculation applies to the smaller active system. In a D assignment the old first-price rule applies when the row’s choices meet the possible holes in the singleton consisting of the current hole. The table determines the price, which may be zero. To see this, intersect $U_y$ with $J_x\subseteq R_x$ at x. This gives $A_e\cap J_x$, which cannot contain an originally permanent hole.

Return to the one-hole notation $`N,D_*,T,V,l,M`$ of the six-list proof, where N now counts **all** assignments at the center and V is the sum of wide contributions to d. All narrow costs, the available amounts and the first prices are unchanged. Only the second cost on eligible wide classes needs revision. Here is the structure used for that revision.

Fix a representative i of a wide row e in an eligible class. Let B be the possible effective holes with this representative fixed, and A the complement in the $a+1$ original effective colors. Write $|B|=h+1$. Then $A_e$ meets B in exactly one color q, so it contains at least two elements of A. The $|A|-1$ rows other than e unreached in this smaller star have all their choices in A, since a choice in B would allow an insertion. By strict unions these rows can be assigned all of A except any specified single element. Consequently **every** representative in $A_e\cap A$ gives the same smaller system on B. Indeed the unreached rows then fill the remaining A colors and the h other rows choose in B, independently of this filling.

Let that system on B have L assignments of which k miss q. Each filling gives $z=(L-k)/k$ and an increase
```math
 k\big(Q(z)-3z\big)
```
over the old second cost. For $h=0,1$ this is zero, since then $z=0,1$ respectively. Thus it is zero for every wide row when $a\le3$. When $h=2$ the possibilities for $(L,k)$ are
```math
 (3,1),\quad(4,1),\quad(4,2),\quad(6,2)
```
and the increases per filling are respectively $4,18,0,8$.

In any eligible class, narrow or wide, the total cost per filling is at most $17(L-k)$. Indeed for $h>0$ one has $z\ge1$ by moving a fixed row containing q to q. This gives an injection from assignments missing q, since the resulting hole recovers the former representative. The price is at most four for $1\le z<2$ and at most 24 for $z\ge2$. A noneligible class has no first price and pays only three per non-D assignment. For $h=0$ both costs vanish.

### Four active rows

Only $h=2$ can cause an increase. Here A is a narrow pair, $`e=A\cup\{q\}`$ in row-set notation, and the unreached pair row has one filling per representative of e in A. This pair is isolated in the narrow forest since every reached row needs at least two choices in B. Only one wide row can use this pair in this way. The two orientations give combined increases $8,36,0,16$ respectively for the four cases above.

With just one wide row, an increase can only occur for component sizes two and three, with wide counts two and one. The system on B is a two-edge path. The increase of eight is covered by the old estimate, which spends at most $102+88+20=210$ of the available 226.

With three wide rows there is only one pair. The margin in (5) of the six-list proof is at least
```math
 2N-58+18T+M\ge 2N+11,
```
since $T\ge2$ and $M\ge33$. This covers the increases of up to 16. The increase of 36 requires $(L,k)=(4,1)$. There are at least $2L+2k=10$ assignments, since each of the $2k$ assignments missing q also admits a reversible change of e to q. The resulting assignments have e outside A. The two price incidences on e cost only one each, because q lies in both remaining rows in B. Thus the allowance of four per wide D incidence in (4) saves another six, as needed. With four wide rows there is no pair.

Suppose there are two wide rows. We need only the two-pair case. Write the pairs as A and P, the singleton as c, the eligible row as X with choices $`A\cup\{q\}`$, and the remaining wide row as Y. It must contain c and at least one element of P, since in B its choices together with the pair P have strict unions. Write s and t for its counts on A and P, respectively.

If $q=c$ and $t=2$, the case $(L,k)=(4,2)$ gives zero increase. The only other possible eligible row with $h=2$ is then $`Y=P\cup\{c\}`$, also with zero increase. If $q=c$ and $t=1$, we have $s=1$ or 2, with just one increase of eight. In the notation of the two-pair calculation of (5) the hole counts are $(1,2+s,2)$ and $J=0$. With $M\ge33$ the margin in (5) is at least $-1$. But $V\ge10$, and of the $4V$ allowed for wide first prices only eight are needed, since Y cannot have $h=2$ and X has only two such D incidences. This suffices.

Now suppose $q\in P$, say $`P=\{q,q'\}`$. Here Y cannot use either pair for an eligible $h=2$ class. Using A would leave X only one choice in B. Using P would leave X and the narrow pair A with identical choices A. Write $C=2t+s$. The hole counts per color in A, P and the singleton are $1,2,C$, respectively. We have $`N=6+C,\ D_*=2N-2,\ V=4+2C`$. Thus the wide second costs before the increase total 24, and at least $120+30C+33$ is available.

For clarity, the following direct counts sharpen the narrow estimates in this case. On fixing the narrow row A with remaining endpoint u, let $I$ indicate $u\in Y$. There is one assignment missing u. For the other assignments X can use u with Y on c or in P, or X can use q with Y on u. Thus $z=2+t+I$ and $h=3$. The price is 24 for $I=0$ and zero otherwise. The two orientations cost $68+34t-7s$ together.

On fixing the narrow row P with q remaining, two assignments miss q. With $I$ now indicating $q\in Y$, the others number $2+s+2I$. Indeed X may use q with Y on c or in A, or Y may use q with X in A. For $I=1$ we have $h=3$ and smaller degree two, giving zero price and total cost $20+17s$. For $I=0$ the cost is at most 68 by $z\le2$ and the price bound of 24. With $q'$ remaining instead, X and the narrow row A fill A, and only Y can move. This orientation costs at most six.

For $t=1$ we have $s\ge1$. The two narrow costs are at most 102 and 74, the wide first prices at most eight and the increase eight. The total is at most $102+74+24+8+8=216$, below the available amount. For $t=2$ the narrow costs total at most $162+10s$. The wide first prices total two and the increase is 36. The cost is therefore at most $224+10s$, again sufficient.

### Five active rows

There are no marks. The general cost bound just proved is $`17(5N-D_*)`$. Since $`D_*\ge2N-2`$, the available $`30D_*`$ exceeds this bound by at least $9N-94$. This proves the result for $N\ge11$. For $6\le N\le10$ we need only consider an eligible wide class with $h\ge2$, since otherwise the original proof applies unchanged.

For $h=2$ there are at least two fillings counting the different representatives in A. In each, the saving on the general cost bound is
```math
 17(L-k)-k\big(Q((L-k)/k)+p\big)\ge20
```
in each of the four cases listed above, using $p\le4$. Two such savings cover even the deficit of 40 at $N=6$.

For $h=3$ the set A is again a narrow pair. There are at least $2L+2k$ assignments by the same reversible change of e to q. Since $L\ge4$ we must have $N=10,\ L=4,\ k=1$. The three rows restricted to B form a tree on four colors. This follows also from the three-row cases in the six-list proof, since each system with a wide row has at least five assignments. In fact these three rows have no choices in A. Otherwise start with the hole q, choosing the representative of e in A to be such a choice. Change e to q and move the row having that choice to the freed color of A. This gives an additional assignment with e on q and a hole in B, whereas the two assignments already counted with e on q have their holes in A. This contradicts $N=10$.

We now have one wide row consisting of A and q, with a tree on B. Choose a leaf of this tree other than q. On the cut of its incident edge, take the side containing q. By the one-wide-row cut formula of the six-list proof we have $K=2,\ z=3,\ h=4$. The price is at most 22. Thus this side alone saves at least $2(51-27-22)=4$, the required deficit at $N=10$.

## Conclusion

The local expected value of f plus retained credits less both costs is nonnegative at every star. Summing and using the transfer gives nonnegative expected total f under uniform coloring of the prescribed domain. The unchanged weighted conflict bound now supplies the claimed coloring and T. All steps are hand estimates.
