# An exact count for three active parts in rank four

This sharpens [the count of marks in rank four](RANKFOUR.md) for [issue 1659](https://github.com/1337isnot1337/solved-conjectures/issues/1659). With three active parts, two pivots can send their leading additional users to the same part. Giving that part two different marks per row then allows more pivot edges. To determine the integer count, we must also count the possible savings from users in the fourth part.

Let $`S=n-T_4(n,c)`$ be the maximum number of vertices with no twin in a maximal $`K_5`$-free graph of order $`n`$ with at least $`t_4(n)-cn\log_2 n`$ edges. Fix $`1/2\lt\alpha=c\log_2 3\le3/4`$. For $`L=\log_3 n`$ and an integer $`m>1`$ put

```math
 \begin{aligned}
 B&=\lfloor\alpha nL\rfloor-t_4(n)+t_4(n-3),
 \\ H&=\left\lfloor\frac{B+13m-4m(m-1)+3\cdot2^m+m+3}{m-1}\right\rfloor.
 \end{aligned}
```

**Theorem.** For some $`\xi\gt0`$ depending only on $`\alpha`$ and every sufficiently large $`n`$ with $`3^{m-\xi}\le\alpha n/3\le3^m`$,

```math
                       S=3+5m+H+2\mathbf 1_{\{\alpha=3/4\}} .
```

The [capacity extension](RANKFOUR.md#interior-coefficients-above-powers) also covers some orders just above a power when $`\alpha\lt3/4`$. We use [the many-part estimates](MULTI.md), [the first recipients](STAR.md) and [the rank-four argument](RANKFOUR.md), in particular Cinna Davis's [rigidity lemma](WINDOW.md#1-rigidity-of-the-main-choices) and [core estimates](CORE.md). This is a written result on intervals of orders in [Tyomkyn and Uzzell's Question 5.3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i3p9/pdf#page=22).

## 1. Construction

Take three independent pivots $`z_1,z_2,z_3`$ and four balanced parts on the remaining vertices. The first three parts are active. In each of $`m`$ rows mark two vertices $`u_s,v_s`$ of part 1 and one vertex in each other part, called $`b_s,c_s,d_s`$ in parts 2, 3, 4 respectively. The three cliques of this row are

```math
 E_{1s}=\{b_s,c_s,d_s\},\quad E_{2s}=\{u_s,c_s,d_s\},\quad
 E_{3s}=\{v_s,b_s,d_s\}.                                          \tag{1}
```

Start with all cross edges among the parts. Delete $`u_sb_s,v_sc_s`$ and all pairs from $`d_s`$ to marks of other parts in other rows. Join **every** pivot to **every** mark.

In each active part $`i`$ choose unmarked users and assign distinct words of length $`m`$ on the three letters of $`E_{is}`$, using the letters without subscripts. Delete the edge to the indicated mark in each row. Give each user its own pivot. In addition make the following assignments.

* In part 1 include every word on $`c,d`$ and give these users $`z_2`$. Also include every word on $`b,d`$ and give these users $`z_3`$. In part 2 include every word on $`c,d`$ and give these users $`z_1`$.
* In each active part include the word consisting entirely of $`d`$ and give it all three pivots.
* In part 1 also take $`m`$ special users with all three pivots. The user indexed by $`s`$ omits both $`b_s,c_s`$ and omits $`d_t`$ at all other positions.
* Include all constant words and their one-position changes in each active part. There are no further pivot edges.

Take $`H`$ users in total. By (3) of [MULTI.md](MULTI.md), $`H=\alpha n-\Theta(n/L)`$. If $`\alpha\lt3/4`$ split the $`H-m`$ users with single omissions as evenly as possible, then place the special users in part 1. At equality fill two active parts except for the marks and one unmarked nonuser each, and assign the remaining users to the third active part. Each filled part needs at most $`n/4\le3^m`$ users and the third takes $`n/4-\Theta(n/L)`$. Thus in either case all words fit and the $`O(2^m+m)`$ prescriptions occupy a vanishing fraction. Outside the indicated singletons each part has many unmarked nonusers.

The marks contribute $`15m-2m-4m(m-1)`$ in pivot edges less cross deletions. Relative to cost $`m-1`$ per user the binary words save $`3\cdot2^m`$ counted with their assigned contacts, and completing all three constant-$`d`$ users adds one contact in part 2 and two in part 3. Each special user saves one edge. Thus the edge count is

```math
                 t_4(n-3)+13m-4m(m-1)-(m-1)H+3\cdot2^m+m+3 ,
```

which meets the budget.

**Clique avoidance.** A forbidden clique needs a pivot and one vertex per part, in particular some $`d_s`$. All other marks in it must come from row $`s`$. At pivot $`z_i`$ the only users outside part $`i`$ that see $`d_s`$ and this pivot are in part $`f(i)`$, where $`f(1)=2`$, $`f(2)=f(3)=1`$. Each such user misses the mark of the third active part in that row. That part must supply a mark, so the user cannot occur in the clique. With only marks the two deleted pairs block the clique. With just one user in part $`i`$ the other marks must form $`E_{is}`$, since the alternative part-1 mark when $`i=2,3`$ misses a required mark. The user misses a member of $`E_{is}`$, again impossible.

**Saturation and distinctions.** Greedily extend to a maximal graph. Same-part pairs stay absent by unmarked nonusers in the other three parts. Each single omission by a user in $`i`$ is blocked by $`z_i`$ and the two remaining marks of its row in (1). At a double omission, the missing edge to $`b_s`$ is blocked by $`z_3,d_s`$ and a part-3 user omitting $`v_s`$. The edge to $`c_s`$ is blocked by $`z_2,d_s`$ and a part-2 user omitting $`u_s`$.

An unmarked nonuser in part $`i`$ cannot gain $`z_i`$ by (1). For one in a different part $`j`$, use the two marks of $`E_{is}`$ outside $`j`$ and a user in $`i`$ omitting label $`j`$ at $`s`$. This witness also works for the constant-word user in part $`j`$ omitting label $`i`$, for active $`j\ne i`$. Hence the pivots stay distinct. Unmarked nonusers distinguish parts and separate part vertices from pivots. In each part the users remain distinct by their omissions and separated from nonusers by their own pivot. Each mark has a nonneighbor among users in other parts, unlike any unmarked part vertex. The prescribed words distinguish marks in the same part, using one-position changes for different rows and part-2 users to separate $`u`$ from $`v`$. Thus the asserted number of singles is attained.

## 2. Upper bound on the contribution of the marks

Take an extremal graph and choose $`\xi`$ small enough for [RANKFOUR.md](RANKFOUR.md), also requiring $`3^\xi\alpha\lt3/4`$ if $`\alpha\lt3/4`$. Use [the notation and representatives of MULTI.md](MULTI.md#2-accounting-in-an-extremal-graph). We will prove

```math
 Z-W+\Pi\le 13m-(|M|-m)(m-1)+3\cdot 2^m+m+3 .                     \tag{2}
```

By [STAR.md](STAR.md) we already know $`\Pi\le3\cdot2^m+m+O(1)`$.

In the undirected graph joining each pivot label to its first recipient, label a vertex incident with both others as 1. The two alignments along these edges give exactly (1), allowing some $`u_s=v_t`$. Write $`\omega`$ for the number of such coincidences, so $`|M|=5m-\omega`$. If the recipient map is a three-cycle then the alignment between 2 and 3 is also forced. Their common $`d_s`$ fixes the matching of rows, so $`u_s=v_s`$ for every $`s`$. Otherwise label the center of the two incoming arrows as 1 and its recipient as 2. This is the function of Section 1.

By [the rank-four count](RANKFOUR.md), $`W`$ includes at least $`(|M|-m)(m-1)`$ missing pairs. More explicitly, starting with families 1 and 2 counts $`m-1`$ from each $`c_s`$ to other rows' $`d`$ marks and from each $`u_s,b_s`$ to other rows' $`c,d`$ marks. Then count $`m-1`$ from each new $`v_s`$ to other rows' $`b,d`$ marks.

Every extra edge from $`z_1`$ to a part-1 mark costs one further missing pair. For $`u_s`$ this is $`u_sb_s`$, forced by clique avoidance with $`z_1,c_s,d_s`$. For a $`v_t`$ absent from the $`u`$ list use $`v_tc_t`$. These missing pairs are distinct and were not counted above. Thus only the required $`3m`$ mark edges of $`z_1`$ contribute after paying for its extra contacts. The other pivots can each see at most $`5m-\omega`$ marks. Allowing up to three pivot edges gives

```math
              Z-W\le 13m-2\omega-(|M|-m)(m-1)+3.
```

This proves (2) for a three-cycle since $`\omega=m`$. If any two pivots are adjacent, at least $`m`$ potential mark contacts of $`z_2,z_3`$ must be absent. Indeed no row's clique $`E_{1s}`$ can be seen in full by both adjacent pivots, while $`z_1`$ already sees it. The additional loss of $`m`$ again gives (2) for large $`m`$. Hence we may take the recipient map in Section 1 and the pivots independent. We have $`Z-W\le13m-(|M|-m)(m-1)`$ and must prove $`\Pi\le3\cdot2^m+m+3`$.

## 3. Forced omissions

Let $`a(i)`$ denote the active label outside $`i,f(i)`$. For $`i=1,2,3`$ these are $`3,3,2`$ respectively. By [STAR.md](STAR.md#2-a-first-recipient-for-every-pivot), for each $`i`$ the representatives with just $`z_i,z_{f(i)}`$ in part $`f(i)`$ realize all but $`O(m^3)`$ binary words on the labels $`a(i),4`$ in $`E_{is}`$. We record two consequences.

**Replacing a user.** When a missing edge from an unmarked part vertex $`x`$ to another part or to a pivot is added, a resulting forbidden clique has one pivot $`z_i`$ and one vertex of each part. If $`x`$ lies in part $`i`$, the clique must contain a whole $`E_{is}`$. Otherwise an ordinary single of $`i`$ sees all its marks by rigidity and can replace $`x`$, as it also sees all other unmarked part vertices of the clique. This would give a forbidden clique before addition.

If $`x`$ lies in part $`f(i)`$, the clique must contain the two marks labeled $`a(i),4`$ in some $`E_{is}`$. Otherwise at least $`2^{m-3}`$ binary words avoid the clique marks as omissions, since only three other part vertices occur. One can choose a representative with such a word, outside the components of $`R`$ of every other user in the clique and different from $`x`$. This rules out only a bounded number of further representatives. It can replace $`x`$, again impossible.

Whenever $`x`$ in either of these parts sees $`z_i`$ it already misses a member of every required set by [Section 2 of MULTI.md](MULTI.md#2-accounting-in-an-extremal-graph). In particular no missing cross pair of users can be witnessed at $`x`$ by such a pivot. Conversely if the omissions hold then $`x`$ must see this pivot, since adding the contact otherwise still leaves all the omissions.

**The other two parts.** Write $`Y_i`$ for all users in part 4 seeing $`z_i`$. Every user of part $`a(i)`$ seeing $`z_i`$ misses every $`d_s`$, and every member of $`Y_i`$ misses each mark of label $`a(i)`$ in $`E_{is}`$. Also every cross pair between these two user sets is missing.

Indeed a contrary incidence would give two adjacent vertices with labels $`a(i),4`$ seeing $`z_i`$, each either a user or a mark of $`E_{is}`$ and at least one a user. Choose a representative of part $`f(i)`$ seeing both by prescribing the other letter when a mark is present and avoiding the components of the users. Add an ordinary single of $`i`$ seeing both and the representative, and add $`z_i`$. This gives a forbidden clique. Consequently a missing cross edge at such a user in part $`a(i)`$ can be witnessed by $`z_i`$ only if the other endpoint is in part 4. Otherwise a part-4 vertex seeing both is needed, impossible since all marks of part 4 are the $`d_s`$.

## 4. The exact saving

Consider only the single users with positive saving $`g_x=t_x-1-(\ell_x-m)`$. They have either two contacts and $`m`$ missed cross marks, or three contacts and $`m`$ or $`m+1`$ missed cross marks.

First consider active parts, excluding users missing every $`d_s`$. By Section 3 these can only see their own pivot and pivots with their part as recipient, and have no missing cross pairs to users. With exactly two contacts there is just one foreign pivot. Indeed in part 1 seeing $`z_2,z_3`$ with $`m`$ omissions forces all $`d_s`$ omitted, by the two requirements on $`c_s,d_s`$ and $`b_s,d_s`$. For each foreign pivot there are at most $`2^m-1`$ possible words, excluding the all-$`d`$ word. With three contacts the user must be in part 1 and must omit both $`b_s,c_s`$ at some row, hence exactly these and all $`d_t`$ for $`t\ne s`$. There are at most $`m`$ possibilities. Repetition within a type would give twins since all other adjacencies are fixed. These users save at most $`3(2^m-1)+m`$ edges.

Next consider active users missing all $`d_s`$. There is no other cross mark omission. Indeed adding such a missing edge could not complete a required set at the user's own or recipient pivots, and at any other pivot the edge would have to go to part 4 by Section 3. The user must see its own pivot and every pivot with its part as recipient. The missing cross pairs to users are exactly those to the union of the $`Y_i`$ over contacts $`i`$ with $`a(i)`$ equal to the user's part. Absence of these pairs is forced, and no other such omission can be witnessed. Thus for each set of contacts there is at most one single user in each part of this form.

Finally consider part 4. Seeing $`z_1`$ or $`z_2`$ forces omission of every $`c_s`$, while seeing $`z_3`$ forces omission of every $`b_s`$. Hence positive saving requires exactly $`z_1,z_2`$ and exactly the $`c_s`$ omissions. Such a user misses all part-3 users seeing either of these pivots. These are its only missing pairs to users. Otherwise an addition producing a forbidden clique with $`z_i`$, $`i=1,2`$, would need an adjacent part-3 vertex seeing $`z_i`$, impossible since all part-3 marks are the $`c_s`$. Thus at most one such single user exists.

Charge the following disjoint missing pairs in $`R`$, keeping the $`Y_i`$ as sets of **all** users with the indicated contact.

* Part 1 contributes at most two more edges, for the all-$`d`$ user seeing all three pivots.
* In part 2 the possible all-$`d`$ contact sets are $`\{1,2\}`$ and $`\{1,2,3\}`$. If $`Y_3`$ is empty the third contact is compulsory, since adding it could not yield a clique with a part-4 vertex. If $`Y_3`$ is nonempty the user with all three contacts misses at least one member of $`Y_3`$. Thus the net contribution is at most two in either case.
* In part 3 the possible all-$`d`$ contact sets are $`\{1,3\},\{2,3\},\{1,2,3\}`$. If both $`Y_1,Y_2`$ are nonempty, charge one missing pair to part 4 per such user, leaving at most one edge saved in total. Part 4 saves at most one more. If $`Y_1`$ is empty, contact 1 is compulsory by the same addition argument and part 4 has no positive saving. For $`Y_2`$ empty too, only the triple remains. Otherwise the triple misses at least one member of $`Y_2`$, giving at most two net edges. Interchange 1 and 2 for the other case.

This adds at most six edges to the first bound, proving $`\Pi\le3\cdot2^m+m+3`$ and (2).

## 5. Completing the count

Write $`h,h_{\mathrm s}`$ for the number of users and their single count. Retaining a cost of at least $`m-3`$ for each nonsingle user in (4) of [MULTI.md](MULTI.md), (2) gives

```math
 (m-1)(h_{\mathrm s}+|M|-5m)+(m-3)(h-h_{\mathrm s})
       \le (m-1)H+\rho,
```

where $`0\le\rho\le m-2`$ is the numerator remainder defining $`H`$. Thus $`h_{\mathrm s}+|M|\le H+5m`$. The construction and at most four single nonusers give $`h_{\mathrm s}+|M|\ge H+5m-O(1)`$, so $`h-h_{\mathrm s}=O(1)`$ and $`h=\alpha n-\Theta(n/L)`$.

At $`\alpha=3/4`$ at most two unmarked nonusers are single. Otherwise three parts of size $`n/4+o(n/L)`$ each would require $`3n/4-o(n/L)`$ users. For $`\alpha\lt3/4`$, the [foreign-pivot estimate](DOUBLE.md#5-vertices-missing-both-pivots) gives only $`o(n)`$ core singles seeing a foreign pivot, since $`mh\ge\lfloor\alpha nL\rfloor-O(n)`$ leaves $`O(n)`$ excess cross misses. Each part has at most $`3^m\le3^\xi\alpha n/3\lt n/4`$ ordinary core singles, leaving a positive proportion of unmarked nonusers in every part since only $`o(n)`$ vertices lie outside the core. Thus no such vertex is single. Adding the three pivots proves the theorem.

## Checks and scope

Run `python3 -I -B check_triple.py` from this directory. For $`m=4`$ and $`\alpha=3/4,2/3,3/5`$, the [checker](check_triple.py) tested the last four integer orders at or below $`3\cdot3^m/\alpha`$. The 12 graphs through order 405 passed the integer floor, deficit, exact single-set and clique checks. In these examples every missing pair already had a common triangle, 212,484 pairs in total. The script also checked 11,480 combinations of contact sets, possible single types and part-4 saving for the final three charges in Section 4.

The finite tests concern the argument and construction, with no optimality claim at these orders. As in [the two-part formula](DOUBLE.md#verification-and-scope), the representative lemma has Lean verification. The integer count is a written theorem.
