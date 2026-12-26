# Sharing coordinates with three or more active parts

**Partial result for [issue 1659](https://github.com/1337isnot1337/solved-conjectures/issues/1659).** [Tyomkyn and Uzzell, Question 5.3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i3p9/pdf#page=22) asks for the minimum number $`T_r(n,c)`$ of vertices with a twin in a maximal $`K_{r+1}`$-free graph of order $`n`$ with at least $`t_r(n)-cn\log_2 n`$ edges. Two vertices are twins when their open neighborhoods are equal. Here $`t_r`$ counts edges in the balanced complete $`r`$-partite graph. Write $`S=n-T_r(n,c)`$ for the maximum number of single vertices, those with no twin.

We use the [core estimates](CORE.md), [second-term theorem](HIGH.md) and [rigidity lemma](WINDOW.md#1-rigidity-of-the-main-choices) of Cinna Davis's project with OpenAI Codex. The [one-active-part formula](CYCLE.md) and [two-active-part formula](DOUBLE.md) determine integer counts in intervals near powers. In the remaining ranges with at least three active parts, we determine the first smaller-order gain from sharing coordinates on such intervals. All these inputs are written results except for the [representative lemma](TwinRepresentatives.lean) as specified below.

Fix $`r\ge4`$ and $`c`$. Set

```math
 \begin{gathered}
 d=r-1,\qquad q=r-2,\qquad p=r-3,\qquad L=\log_d n,
 \\ \alpha=c\log_2 d,\qquad 2/r\lt\alpha\le1,\qquad k=\lceil r\alpha\rceil,\qquad
 D_*=\lfloor\alpha n L\rfloor .
 \end{gathered}
```

For an integer $`m>1`$ put $`B=D_*-t_r(n)+t_r(n-k)`$.

**Theorem.** There exists $`\xi>0`$ depending only on $`r,\alpha`$ such that for $`d^{m-\xi}\le\alpha n/k\le d^m`$ as $`n`$ tends to infinity,

```math
                     S=\frac{B+kq^m}{m-1}+O_{r,\alpha}(m^2 p^m).       \tag{1}
```

Thus the saving over $`B/(m-1)`$ is asymptotic to $`kq^m/(m-1)`$. In particular the coefficient is linear in the number of active parts. Giving each ordered pair of active parts all possible double contacts would violate a clique constraint. The integer answer at general orders remains open. The next results [determine a second saving](STAR.md), [count the marks in rank four](RANKFOUR.md) and give exact formulas for [three active parts](TRIPLE.md) and [four active parts](PAIRS.md) in that rank.

## 1. Construction

Use labels $`1,\ldots,r`$, the first $`k`$ active. Choose a function $`f`$ on active labels with $`f(i)\ne i`$. In this section take a directed cycle, so $`f(i)`$ is the successor of $`i`$. We give the clique and saturation arguments for general $`f`$ to allow later reuse.

Reserve $`k`$ pairwise nonadjacent pivots $`z_i`$. Balance the remaining vertices into $`r`$ parts with those labels. In each part mark one vertex for each of $`m`$ coordinates. Start with all cross edges. The $`r`$ marks in each coordinate form a clique. Delete every cross pair of marks from different coordinates, for $`W_0=rd\binom m2`$ deletions. Join $`z_i`$ to the $`d`$ marks of labels other than $`i`$ in each coordinate. Denote that set in coordinate $`s`$ by $`E_{is}`$.

In each active part $`j`$ choose unmarked users and assign them distinct words of length $`m`$ on the $`d`$ labels other than $`j`$. Every user sees its own pivot. A user in part $`f(i)`$ also sees $`z_i`$ if its word avoids $`i`$. There are no other pivot edges. In each coordinate delete the pair from the user to the mark named by its letter. Include in part $`f(i)`$ all $`q^m`$ words avoiding $`i`$. In every active part include a constant word and all its one-coordinate changes.

With $`h`$ users the edge count is

```math
                 t_r(n-k)+kdm-W_0-(m-1)h+kq^m.                     \tag{2}
```

Take $`h=\lfloor(B+kdm-W_0+kq^m)/(m-1)\rfloor`$ and divide the users as evenly as possible across active parts. To see that they fit, put $`C=kd/r-\alpha+\alpha\log_d(\alpha/k)>0`$ as in [HIGH.md](HIGH.md). Since $`t_r(n)-t_r(n-k)=kdn/r+O_r(1)`$, $`m=L+O(1)`$ and $`q^m=o(n/L^2)`$, we have

```math
 L(\alpha-h/n)=C+\alpha(m-\log_d(\alpha n/k))+O_{r,\alpha}(1/L).      \tag{3}
```

Here and below take $`0\lt\xi\lt1`$. The number per active part is $`\alpha n/k-\Theta(n/L)`$. It fits the part and the $`d^m`$ words, and exceeds the required $`O_r(q^m+m)`$ words. There are many unmarked nonusers in every part.

A forbidden clique must use one pivot $`z_i`$ and one vertex per part. The part $`i`$ must supply a user. The only other possible user is in part $`f(i)`$. The remaining marks lie in a single coordinate since there are at least $`r-2\ge2`$ of them. Without a second user, the first misses one of these marks. With a second user, that user avoids $`i`$ and so misses one of the remaining marks.

Each missing pair specified by a word is blocked by the user's own pivot and the rest of its $`d`$-mark coordinate at that pivot. Thus the words remain distinct under any greedy saturation. Within a part, nonusers see every mark of every other part, and users are distinguished from them by their omissions. Pairs within a part cannot be added since unmarked nonusers in the other parts block them. Unmarked vertices in different parts are adjacent. At most $`rm+k`$ users could then have a twin among marks or pivots. This proves $`S\ge(B+kq^m)/(m-1)-O_r(m)`$.

## 2. Accounting in an extremal graph

Choose $`\xi`$ smaller than $`\delta`$ and $`\delta/(2\alpha)`$ for the constant $`\delta`$ of the [rigidity lemma](WINDOW.md#1-rigidity-of-the-main-choices). By (3) and the construction an extremal graph satisfies $`L(\alpha-S/n)\le C+\alpha\xi+O(1/L)`$, so that lemma applies. In particular we may label the graph off the $`k`$ pivots as $`r`$ independent parts extending a complete multipartite core. For every active $`i`$ there are $`m`$ disjoint cliques $`E_{is}`$, each with one mark of every label other than $`i`$ and all adjacent to $`z_i`$. Mark the union $`M`$ of the cliques. Different families may overlap.

An ordinary core single in part $`i`$ sees just its own pivot, misses one member of each $`E_{is}`$ and sees every other vertex outside its part off the pivots. Each clique of marks outside part $`i`$ containing no whole $`E_{is}`$ is seen by some such single. These are the properties of the rigidity lemma used below.

An unmarked part vertex is a user if it sees a pivot. As in [DOUBLE.md, Section 2](DOUBLE.md#2-net-savings-and-distinct-representatives), an unmarked nonuser sees all vertices of the other parts. Otherwise a missing cross edge would need a common $`d`$-clique in just $`r-2`$ parts. At most $`r`$ nonusers are single. Write $`U`$ for the users and $`h_{\mathrm s}`$ for their single count. Let $`R`$ be the graph on $`U`$ of missing cross pairs. Write $`Z`$ for pivot-to-mark plus pivot-to-pivot edges, and $`W`$ for missing cross pairs of marks.

For a user $`x`$, write $`t_x`$ for its number of pivot contacts and $`\ell_x`$ for its missing cross pairs to marks. If $`x`$ sees $`z_i`$, it must miss a mark of a different label from itself in every $`E_{is}`$. In part $`i`$ this is immediate. In another part $`j`$, an ordinary single in $`i`$ sees the $`d-1`$ marks left after dropping label $`j`$, as well as $`x`$. These vertices together with $`z_i`$ cannot form a forbidden clique. Thus $`\ell_x\ge m`$.

The saving of $`x`$ compared with the usual cost $`m-1`$ is $`g_x=t_x-1-(\ell_x-m)`$. Let $`P`$ consist of single users with $`g_x\gt0`$. Set $`\Pi=\sum_{x\in P}g_x-e(R)`$. Nonsingle users have nonnegative cost since $`m\ge k`$ eventually. Counting all pairs gives

```math
      e(G)\le t_r(n-k)+Z-W-(m-1)h_{\mathrm s}+\Pi,\qquad
      S\le k+|M|+h_{\mathrm s}+r.                                 \tag{4}
```

A user's type comprises its part, its set of pivot contacts and its set of missed cross marks. Consider the tree components of $`R`$ whose vertices all belong to $`P`$, allowing isolated vertices. Let $`b`$ be their number. Apply the [representative lemma](DOUBLE.md#2-net-savings-and-distinct-representatives) to these blocks. It gives one representative per component with all types distinct. Indeed, give all vertices outside $`U`$ individual types. Users in distinct parts are permitted to be adjacent and have all such adjacencies outside their own component. Their adjacencies to all nonusers, marks and pivots are determined by their type. The representative lemma requires only single vertices in the chosen blocks and these type conditions. The representatives see one another across different parts.

## 3. Bounding repeated types with larger savings

We prove $`\Pi\le b+O_r(p^m)`$. The issue is that a user with three or more contacts can save more than one edge. Its type may occur many times, distinguished by missing pairs to other users.

**Type count.** Fix the part and a set of $`t\ge3`$ pivot contacts for a user of $`P`$. Write $`a=\ell_x-m`$, so $`0\le a\le t-2`$. Choose one missed mark in each coordinate of the first family. At most $`a`$ of these chosen misses can be outside any other family, since $`m`$ misses must belong to that family. Thus at most $`(t-1)a`$ chosen positions are exceptional. At every other position the chosen mark must avoid all $`t`$ contact labels as well as its own part label. There are at most $`r-t`$ choices, or $`r-t-1`$ if the user's part is outside the contact labels. The $`a`$ remaining marks can be recorded using $`O_r(m^a)`$ choices.

For $`t\ge4`$, the possible types therefore number $`O_r(p^m)`$. Indeed the polynomial factors are absorbed by the gap between $`r-t`$ and $`p=r-3`$, and zero ordinary choices makes the case impossible for large $`m`$. The same bound holds for $`t=3`$ with $`a=0`$ or with the user's part outside the contact labels. For $`t=3,a=1`$ in a contact part the estimate is $`O_r(m^3 p^m)`$, using at most two exceptional positions. In particular $`X=\{x\in P:g_x\ge2\}`$ has only $`O_r(p^m)`$ types.

**Multiplicity.** Let $`K=4k`$ and let $`Y`$ consist of users with at least $`K`$ neighbors in $`X`$ in the missing-pair graph $`R`$. Consider members of $`X`$ of one type having fewer than $`K`$ neighbors in $`Y`$ in $`R`$. We claim that their number is bounded in terms of $`r`$ only.

For a subfamily of these users, keep a set $`C_0\subseteq Y`$ missed by every member. Initially it is empty. If the family has at least two members, some member $`x`$ misses a user $`y`$ outside $`C_0`$ across parts. Otherwise the members have the same open neighborhood. Take a common $`d`$-clique witnessing the missing pair $`xy`$. Make a list of $`y`$ and the users of this witness. It has at most $`r`$ entries and is disjoint from $`C_0`$. Every family member misses a list entry across parts. Indeed they all see the witness vertices that are not users by equality of types. All list entries are outside the common part since $`y`$ is across parts and the witness sees $`x`$. Seeing the whole list would therefore give a forbidden clique.

Each list entry outside $`Y`$ covers fewer than $`K`$ family members by definition of $`Y`$. For each entry in $`Y`$ restrict to the subfamily missing it and enlarge $`C_0`$ by this entry. These subfamilies together with at most $`rK`$ discarded members cover the original family. The branching has at most $`r`$ children and depth at most $`K`$, since the remaining members have fewer than $`K`$ neighbors in $`Y`$. This proves the claim.

**Charging the other users.** Put $`E=e(R[X\cup Y])`$. Both $`|Y|`$ and the number of members of $`X`$ with at least $`K`$ neighbors in $`Y`$ are at most $`2E/K`$. Thus $`|X|\le 2E/K+O_r(p^m)`$.

Let $`v_C,e_C`$ count vertices and edges of a component of $`R`$. Its contribution to $`|P|-e(R)`$ is at most one for each tree counted by $`b`$, at most zero for other trees, and at most $`v_C-e_C`$ otherwise. Also

```math
 \sum_C\max(0,e_C-v_C)\ge E-|X\cup Y|.
```

Indeed in each component meeting $`X\cup Y`$, at least one additional edge per outside vertex is needed to connect those vertices to the induced subgraph. Since $`g_x\le k-1`$,

```math
 \begin{aligned}
 \Pi &\le b+(k-2)|X|-\sum_C\max(0,e_C-v_C)
 \\ &\le b+(k-1)|X|+|Y|-E\le b+O_r(p^m).
 \end{aligned}
```

## 4. Acyclic orders for each pivot

Let $`N_i`$ count representatives in active parts $`j\ne i`$ with exactly the two contacts $`z_j,z_i`$. Such a user misses exactly $`m`$ cross marks, one per $`E_{is}`$. Let $`N_*`$ count representatives with three contacts including their own part's pivot and $`m+1`$ missed cross marks. The type count above covers all remaining cases except double contacts at a user outside both contact parts. Such a user has at most $`r-3=p`$ choices in each coordinate of the first family because the misses belong to both families and avoid its own part. Consequently

```math
 \Pi\le\sum_{i=1}^k N_i+N_*+O_r(p^m),\qquad
 N_*=O_r(m^3p^m).                                                  \tag{5}
```

Fix a pivot $`z_i`$ and a coordinate $`s`$. Use the $`d`$ labels other than $`i`$ as vertices of a directed graph. Draw $`j\to a`$ whenever a representative counted by $`N_i`$ from part $`j`$ omits the mark of label $`a`$ in $`E_{is}`$. This graph is acyclic. Otherwise choose one such user for each arrow of a directed cycle. The users see all marks in $`E_{is}`$ outside its cycle labels, and an ordinary single in $`i`$ sees those marks by rigidity. The users are mutually adjacent, as well as adjacent to that ordinary single. Together with the retained marks and $`z_i`$ this gives a forbidden clique.

In a topological order let $`u_{sj}`$ count labels after $`j`$. At most $`\prod_s u_{sj}`$ representatives in $`N_i`$ come from $`j`$, since the word of omissions determines their type. Summing over all $`j\ne i`$ and using the arithmetic-geometric mean inequality gives

```math
 N_i\le\sum_{j\ne i}\prod_s u_{sj}
      \le\sum_{j\ne i}\frac1m\sum_s u_{sj}^m
      =\sum_{a=1}^q a^m=q^m+O_r(p^m).                              \tag{6}
```

Finally $`Z=O_r(m)`$, $`|M|=O_r(m)`$ and $`W\ge0`$. Equations (4)–(6) and the budget give the upper bound in (1).

## Checks and limits

[`check_multi.py`](check_multi.py) uses the [existing graph checker](check_examples.py). Run `python3 -I -B check_multi.py` with assertions enabled. For cycle assignments the checker fills the ordinary alphabets, checks the edge count, verifies a blocking clique at each of 4,281 prescribed omissions, then saturates and checks all single vertices and all missing edges. It checked 14 graphs in ranks four through six up to order 354. These verify construction details without an inference of optimality at those orders.

This is a written partial result. The [Lean theorem used in Section 2](DOUBLE.md#verification-and-scope) concerns only selection of representatives from blocks of single vertices. The structural inputs, asymptotics and counting arguments here are not Lean verified. The [earlier source review](REVIEW.md) covers the same question and the closely related threshold problem. The aim here is to isolate a correction beyond the order scales in [WINDOW.md](WINDOW.md) when at least three parts are active.
