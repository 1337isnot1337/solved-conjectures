# Aligning three systems of five-sets

We prove the row inequality (2) of [the critical estimate](five.md), apart from the equality case handled there. Use its notation. In B and D write
```math
 X_i=\min(x_i,16-x_i),\qquad Z_i=\min(Y_i,32/3).
```
We choose rows in these systems with complement weight at most 12, all nonrow pairs of weight at most $`X_i\le8`$ and all nonrow triples of weight at most $`Z_i`$.

Indeed, take a row maximizing its terminal increment, the total less the weight of its complement. This increment is at least four, at least $`x_i`$ and at least $`Y_i/2`$. To see this, expose a uniformly random order of all five positions, a maximizing pair or a maximizing triple, respectively. Expected increments within each set are nondecreasing by supermodularity and exchangeability. The first increment vanishes and the last is bounded by the maximum terminal increment. Thus the complementary weight is at most $`\min(12,16-x_i,16-Y_i/2)`$, which gives the claimed bounds.

## Which sets can cause trouble

At b four in the row inequality, the right side is 48, and at least one of the two systems with complement weight at most 12 contributes only that complement. For b one, two and three, mark a set T of $`b+1`$ positions in i if
```math
 w_i(T)+\sum_{\ell\ne i} N_\ell(b)\ge11b+4 ,
 \tag{1}
```
where $`N_A(b)=M_A(b)`$, and $`N_i(1),N_i(2),N_i(3)`$ in B and D are $`0,X_i,Z_i`$. Only a marked set containing the row can cause failure. A mark costs
```math
 w_i(T)-M_i(b)\ge4+D_b.
 \tag{2}
```
In particular this is a lower bound on the added weight when adjoining the mark to a set that does not contain it.

In A all marks weigh at least 15. For pairs this follows directly, for triples use $`X_B+X_D\le11+u-v\le11`$, and for four-sets use $`Z_B+Z_D\le64/3`$. Two different marks are impossible, since we could start with the smaller and gain at least four by adjoining the other. Choose an A row outside its possible mark. Such a row weighs at most one if there is a mark. Otherwise take a minimum singleton of weight at most $`16/5`$. This handles A and also zero columns. Designate a heaviest position in A as column one.

In B or D the single-column constraint is only to put a mate z of the chosen row y in column one with
```math
 w_i(yz)\lt15-u .
 \tag{3}
```
Indeed every other A singleton weighs at most $`v-u`$ and $`v+x_B+x_D\le11+u`$. If (3) imposes any restriction at all, we are outside the ordinary case, $`v=u`$, and this is the only input with a positive pair maximum outside A. If there is no possible mate, all four incident pairs weigh at least four. Their sum is at most 16, by adjoining the positions one at a time. Thus $`u=11`$ and all four pairs weigh four. Every set of size j through the row has weight $`4(j-1)`$, and every other j-set has at most this weight by adjoining the row. If some pair weighs below four, take one of its endpoints as row and the other as mate. The complement bound still holds by the incident pair of weight four, and $`x_i=4,Y_i=8`$ give the other two bounds automatically. If every pair weighs four, this is exactly the exceptional case in [the link argument](five.md).

### At most one input at each size

In the following, marks are in B and D. Triple marks are confined to one input. Indeed
$`v+X_B+X_D\le19`$
by the alternatives in the critical estimate, since $`e\le8`$, $`u\le11`$ and each $`X_i\le8`$. Triple marks in both would give
```math
 Y_A+Y_B+Y_D\ge52-v-X_B-X_D\ge33,
```
contrary to the bound 30 from $`D_3\ge3`$. Four-set marks in both would give
```math
 \sum_i M_i(4)\ge74-Y_A-Y_B-Y_D\ge44 ,
```
contrary to $`D_4\ge3`$. Also, a four-set mark weighs at least $`37-16-32/3=31/3`$ and costs at least seven by (2). Thus there is at most one such mark altogether.

If the omitted position of a four-set mark has terminal increment at least four, take it as row. Indeed the mark has weight at most 12, so $`Y_i\le5`$ by (2). This preserves all the stated bounds, and some mate in (3) exists since otherwise the incident pairs would force $`Y_i\ge8`$. For any four-set mark still containing the row, its omitted position j now has terminal increment below four. We call j the omission. It always qualifies for (3), since any pair through it weighs less than four.

### Triple sizes

Suppose B has a triple mark, interchanging names if needed. It weighs at least $`26-v-X_D`$. In the ordinary case this is at least $`15-e+x_B\ge7+x_B`$. If both pair maxima vanish outside A, it is at least ten. In the remaining alternative, $`v=u`$, and the bound is at least seven when $`x_B=0`$, or at least 15 when $`x_B>0`$ since then $`X_D=0`$. Consequently a mark of weight above nine is the sole triple mark. Indeed, adjoining a second would gain at least seven unless $`v=u`$ and $`x_B>0=X_D`$ outside the ordinary case. There two triple marks would have sum at least 30 but at most $`16+x_B\le27`$.

## Making the permutations

Ignore marks not containing their own row. If only a four-set mark remains, fix the other orders, satisfying (3). For $`u\ge6`$ put the omission in column one. The other two triple weights then sum to at most $`16-u+32/3\lt21`$, so the bound 37 is strict. For $`u\lt6`$ put the omission in a column minimizing the sum on the complementary triple in the other two inputs. The mean of this sum is at most $`12+8=20`$, by nondecreasing mean increments on the four columns, with zero first increment outside A. There is no difficulty with (3) in the marked system. Its triple maximum is at most nine by (2), so at most one of the four row pairs could have weight at least $`15-u>9`$.

### All relevant triple marks weigh at most nine

Use B as the triple-marked system and assume at least one such mark through its row. Then $`v+X_D\ge17`$. In the ordinary case $`e\ge6`$ and $`X_D\le11-u\le5`$. In the other case necessarily $`v=u\ge9`$, $`x_B=0`$ and $`X_D\ge6`$. In both cases $`u\ge6`$, so assign any omission to column one, which settles the four-set condition as just proved.

In the ordinary case any A pair omitting one of the two heaviest positions weighs at most $`16-e\le10`$. Hence only that one pair of columns can cause equality or worse at b two. In the other case any pair omitting column one weighs at most $`16-u\le7`$. Among the D column pairs at most one can have weight at least $`17-u\ge6`$. Indeed the D complement weighs at most $`16-x_D\le10`$ by the original terminal choice. Neither possible change of D row above can arise here, since $`x_D\ge6`$ excludes both $`x_D=4`$ and $`Y_D\le5`$. Two such pairs would already have sum at least 12 and their intersection weighs zero. Fix D respecting (3) and its possible omission. Again only a single pair of columns can be dangerous, and it contains the first column.

In B, (3) is free. If B has the omission, every triple mark is contained in the four-set mark, since otherwise adjoining the triple would gain at least seven on top of $`31/3`$. Thus the dangerous column pair, containing the omission, cannot complete a marked triple with the row. Otherwise there is a pair of B columns that does not complete a marked triple. If all six did, exposing the row and one column and then the other three columns would cost at least seven at each of the last three steps, by the triple bounds above and supermodularity. Put such a safe pair in the dangerous slots.

### A triple mark of weight m above nine

Here m denotes the weight of the unique triple mark in B, assumed to contain its row. A four-set mark cannot occur in B since it requires $`Y_B\le9`$. First consider the case with no remaining omission, or with $`u\ge6`$. Fix D, putting any omission in column one.

If (3) is free in B, put the other two positions of the marked triple on a column pair S minimizing the sum in A and D. The mean of this sum is at most
```math
 \tfrac23(Y_A+Y_D)\le\tfrac23(30-m)\lt26-m
```
by averaging increments and $`m\le16`$. This works. If (3) restricts B, then $`v=u`$, $`X_D=0`$ and $`m\ge26-u\ge15`$. Put a position outside the marked triple in column one. Either works since its terminal increment is at most $`16-m`$. The other two positions of the mark thus occupy a pair on which A weighs at most $`16-u`$, giving a strict bound since $`u\ge10`$.

It remains that D has an omission and $`u\lt6`$. There is no restriction (3) in B, as it would require $`m\ge26-u>16`$. We assign the two mates of the marked B triple to a pair S. Assign the D omission to one of the same two columns, say j. The B triple complementary to j has weight at most $`16-m`$, since its intersection with the marked triple is a singleton.

* For $`m\le11`$ take j to be the first column. The complementary sum in A and B is at most $`16-u+16-m\lt21`$. Choose the other column of S minimizing the A pair weight with column one. This weight is at most $`u+(16-u)/3\lt10`$ by supermodularity. The D pair weighs less than four, giving the required bound at b two.
* For $`m>11`$, the complementary sum in A and B is at most $`16+16-m\lt21`$ for either choice of j in S. Take a minimum A pair S and place a minimum D column pair through the omission there. The latter weight is at most $`Y_D/2`$, by extending the omission to a triple. Thus the total at b two is at most
```math
 m+\tfrac23Y_A+Y_D/2\le20+m/3-Y_D/6\lt26 .
```
  If the first column belongs to S, use it as j. Otherwise either remaining D position can go there, since $`Y_D\le9\lt15-u`$ also bounds every pair.

These choices meet all the restrictions and prove the row inequality.
