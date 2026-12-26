# The next saving in higher ranks

This sharpens [the common recipient theorem](STAR.md) for [issue 1659](https://github.com/1337isnot1337/solved-conjectures/issues/1659). Even with the optimal first recipients fixed, the next coefficient depends on how many copies of each word are possible. Several users can have the same word and different omissions of a single extra edge. Edges between pivots can also help at this scale.

Use the notation and size hypotheses of [MULTI.md](MULTI.md), with $`r\ge5`$, $`d=r-1`$, $`q=r-2`$, $`p=r-3`$, $`2/r\lt\alpha=c\log_2 d\le1`$, $`k=\lceil r\alpha\rceil`$ and $`B=\lfloor\alpha n\log_d n\rfloor-t_r(n)+t_r(n-k)`$. Put

```math
 J=\binom{k-1}2mp^{m-1},\qquad K=((k-1)p+k-2)p^m.
```

**Theorem.** For $`d^{m-\xi}\le\alpha n/k\le d^m`$ as $`n`$ tends to infinity, the maximum count $`S=n-T_r(n,c)`$ of vertices without twins satisfies

```math
        S=\frac{B+kq^m+J+K}{m-1}+O_{r,\alpha}(m(p-1)^m).
```

Here $`\xi`$ is a sufficiently small positive constant as in [STAR.md](STAR.md). In particular the error is only linear in $`m`$ at rank five. There is also a structural consequence. Label the pivots as in Section 1 according to any choice of first recipients from [STAR.md](STAR.md#2-a-first-recipient-for-every-pivot). In every extremal graph at sufficiently large orders in the interval, at least $`k-3`$ of $`z_3,\ldots,z_k`$ are adjacent to $`z_1`$ or $`z_2`$. For $`r\ge6`$ exactly $`k-3`$ are.

This is a written partial result on [Tyomkyn and Uzzell's Question 5.3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i3p9/pdf#page=22). The main earlier inputs are [the core estimates](CORE.md) and [rigidity lemma](WINDOW.md#1-rigidity-of-the-main-choices) from Cinna Davis's project with OpenAI Codex, the [representative lemma](DOUBLE.md#2-net-savings-and-distinct-representatives) and [the first two savings](STAR.md).

## 1. Construction

Use [the construction of STAR.md](STAR.md#1-the-construction), including all required words and the double omissions in part 1. Thus the first recipients are $`f(1)=2`$ and $`f(i)=1`$ for $`i\ne1`$. Add the pivot edges $`z_1z_i`$ for $`4\le i\le k`$.

Specify second recipients $`g(1)=g(2)=3`$, $`g(i)=2`$ for $`i\ge3`$. Write $`A_i`$ for the $`p`$ labels outside $`i,f(i),g(i)`$. All words below refer to mark omissions. We use the following families.

* In part 3 take all words on $`A_1=A_2`$. Grant them $`z_2`$ in addition to their own pivot. Call these the designated words for $`i=1`$.
* In part 2, for $`i\ge3`$, designate all words on $`A_i`$ which are not on any other $`A_j`$ with $`j\ge3`$. This discards at most $`O_r((p-1)^m)`$ words per pivot. Each designated word already has $`z_1,z_2`$.

Keep the original required words and include every constant word in each active part. An additional copy of a designated word keeps the original contacts and omissions unless otherwise specified. We add one group of auxiliary users for each $`i\ne2`$. Different groups have **no** edges between them.

**For $`i=1,3`$.** Take a clique of $`p`$ auxiliary users, one of each label in $`A_i`$, seeing just $`z_i`$ among pivots and seeing no marks. For each designated word in part $`g(i)`$ make $`p`$ additional copies seeing $`z_i`$, each missing a different user of this clique.

**For $`4\le i\le k`$.** Choose a label $`w\ge4`$ different from $`i`$. Add a clique of $`p`$ auxiliary users, one of each label outside $`1,2,w`$. They see just $`z_1,z_i`$ among pivots and see no marks. For each designated word in part 2 make $`p`$ copies also seeing $`z_i`$, each missing a different user of the auxiliary clique. Also make one copy with contacts $`z_2,z_i`$ only, with no auxiliary omission.

Keep every other cross pair involving unmarked part vertices. All mentions of an auxiliary are local to its own group.

**No forbidden clique.** First suppose two pivots occur. They must be $`z_1,z_i`$ with $`i\ge4`$. Apart from the auxiliary clique of their group, the only possible unmarked part vertices are in parts 1 and 2. If an auxiliary is present there are no marks, so we need the whole auxiliary clique and both these parts. But every part-2 user seeing both pivots misses an auxiliary. Otherwise all marks lie in a common row, since at least $`r-3\ge2`$ marks must occur. They avoid labels $`1,i`$. With a part-2 user we need all $`p`$ marks on $`A_i`$, impossible by its word. Without one we need all $`q`$ marks outside $`1,i`$ and a part-1 user seeing $`z_i`$, impossible by the first-recipient construction.

With just one pivot $`z_i`$ and no auxiliary, users can occur only in parts $`i,f(i),g(i)`$. At least $`p`$ marks occur and lie in one row. The last user present in that order misses a mark outside the preceding labels in this row. This includes a part-1 user with a double omission as in [STAR.md](STAR.md).

If an auxiliary from a group indexed by $`4,\ldots,k`$ occurs with a single pivot, no mark can occur. Its excluded label $`w`$ has no user for that pivot outside the other auxiliary groups, impossible. With an auxiliary of group $`i=1,3`$ we need every member of its clique, and users of parts $`i,f(i),g(i)`$. Each user of $`g(i)`$ seeing $`z_i`$ misses a member of that clique.

**Distinctions under saturation.** In a group $`i=1,3`$, adding a copy's edge to its omitted auxiliary gives a forbidden clique. Use the copy, $`z_i`$, the whole auxiliary clique and original users of parts $`i,f(i)`$ with constant words $`f(i),g(i)`$ respectively.

For $`i\ge4`$, neither the original part-2 user nor any copy can gain a missing auxiliary or an absent contact among $`z_1,z_i`$. The two pivots, all $`p`$ auxiliaries, the part-2 user in question and an original part-1 user with constant word 2 would form a forbidden clique.

All mark omissions of nonauxiliary users are still blocked by the original witnesses, which can use original constant words. Thus users in the same part with different words remain distinct. Nonauxiliary users in different parts are adjacent. Copies of the same word are separated by the missing pairs and contacts just checked. As in [MULTI.md](MULTI.md#1-construction), at most $`O_r(m)`$ of these users can have a twin among marks, pivots and auxiliaries.

**Counting.** Relative to cost $`m-1`$ per user, granting $`z_2`$ to the part-3 words on $`A_1`$ saves $`p^m`$ edges. Each additional copy saves one edge, either with two contacts or with three contacts and one missing user pair. Thus the further saving is

```math
 p^m\left(2p+(k-3)(p+1)\right)-O_r((p-1)^m).
```

Adding the $`p^m`$ gives $`K-O_r((p-1)^m)`$. The auxiliaries cost only $`O_r(m)`$ in total since they see every nonauxiliary user of another part except for the omissions already charged to the copies.

For clarity, put $`D=\sum_{j=0}^{k-3}(-1)^j\binom{k-3}{j}(p-j)^m`$, the exact number of designated words per pivot in part 2 by inclusion-exclusion. Let $`e_0`$ count pairs in different auxiliary groups at different labels and put

```math
 K'=(1+p)p^m+[p+(k-3)(p+1)]D,\qquad
 A=e_0+p[(k-1)qm-(k-3)].
```

Here $`A`$ is the extra cost of the auxiliaries relative to the usual $`m-1`$, as each misses $`dm`$ marks and sees one or two pivots. With $`h`$ users including auxiliaries, the number of edges before saturation is

```math
 t_r(n-k)+kdm-rd\binom m2-(m-1)h+kq^m+J+K'+(k-3)-A.
```

Take the largest $`h`$ satisfying the edge budget in this formula. After placing auxiliaries divide the remaining users as evenly as possible over active parts. The $`O_r(q^m+mp^m)`$ prescribed users fit by the same size calculation as in [MULTI.md](MULTI.md#1-construction). This gives the lower bound with error at most $`O_{r,\alpha}(m+(p-1)^m/m)`$.

## 2. Counting the savings after missing edges

For the upper bound take an extremal graph. Use the notation, pivot labels and chosen representatives in [MULTI.md](MULTI.md#2-accounting-in-an-extremal-graph) and [STAR.md](STAR.md). We keep $`f(1)=2`$, $`f(i)=1`$ otherwise, as forced there after relabeling. For now there is no restriction on the second recipients. Write

```math
                   L_0=m^2(p-1)^m.
```

An error of $`O_r(L_0)`$ in $`\Pi`$ suffices by (4) of [MULTI.md](MULTI.md), since marks, pivot incidences and pivot edges contribute only $`O_r(m)`$ to the count of singles. We reduce $`\Pi`$ to contributions from users that are mutually adjacent across parts.

Recall that $`P`$ consists of single users with positive saving $`g_x=t_x-1-(\ell_x-m)`$, where $`t_x`$ counts contacts and $`\ell_x`$ counts missed cross marks. Let $`R`$ be the graph of missing cross pairs of users. Then $`\Pi=\sum_{x\in P}g_x-e(R)`$. All degrees and neighbors in this section refer to $`R`$. Put $`Y=\{y:|N_R(y)\cap P|\ge2k\}`$.

**Exceptional users.** Only $`O_r(m^{r-3})`$ members $`x\in P`$ with fewer than $`2k`$ neighbors in $`Y`$ have a neighbor $`y\notin Y`$. For each such $`x`$ fix one such $`y`$ and a common $`d`$-clique witnessing this missing pair. We may assume it contains at most $`r-3`$ marks. Indeed it needs at least one pivot. With a single pivot $`z_i`$ the part vertices together with $`x,y`$ use all $`r`$ labels. Replace the vertex in $`i`$ by an ordinary single there, seeing all other part vertices since the marks among them cannot contain a whole $`E_{is}`$. Thus neither endpoint can be in $`i`$, and any witness mark in $`i`$ can be eliminated. Group the users $`x`$ by part, contacts and the marks of this witness. There are $`O_r(m^{r-3})`$ groups.

Inside a group keep a set $`C`$ of vertices in $`Y`$ missed by every remaining member, initially empty. Pick a remaining member and list its chosen $`y`$ and the users of its witness. This list has size at most $`r`$ and is disjoint from $`C`$. Every member misses a list entry across parts. Indeed all see the witness pivots, nonusers and marks by the grouping, and seeing all the list would give a forbidden clique. An entry outside $`Y`$ accounts for fewer than $`2k`$ members by definition. For each entry in $`Y`$ recurse on the members missing it with that entry added to $`C`$. At depth $`2k`$ no members remain. This proves the bound, which is $`O_r(L_0)`$ also when $`r=5`$.

**The remaining weights.** For each $`x\in P`$ with at least $`2k`$ neighbors in $`Y`$ charge half of each such edge against $`g_x\le k-1`$, covering its saving. Ignore the positive contributions of the exceptional users. Every remaining member $`x`$ of $`P`$ has degree less than $`2k`$ and all neighbors in $`Y`$, so lies outside $`Y`$. Charge all incident edges to it. This is disjoint and no half-charge has used any such edge, since its other endpoint can charge only toward $`Y`$.

Retain the users just charged in full with positive weight $`g_x-\deg_R(x)`$, calling these the counted users. Thus $`\Pi`$ is at most their total weight plus $`O_r(L_0)`$. They are mutually adjacent across parts. Each type (part, contacts and missed cross marks) has bounded multiplicity among them. Indeed apply the [same branching argument](MULTI.md#3-bounding-repeated-types-with-larger-savings) on common missed users. Within a type, if two or more members remain, one misses a further user as otherwise they are twins. The witness list covers the entire family by equality of types. All misses are in $`Y`$, so branching has depth at most $`k-2`$ by positive weight.

## 3. The words that matter

Call part 1 central. Write $`M_s`$ for the $`d`$ marks of $`E_{1s}`$ with labels $`2,\ldots,r`$. By the alignment in [STAR.md, Section 2](STAR.md#2-a-first-recipient-for-every-pivot), $`E_{is}`$ for $`i\ge2`$ consists of the marks in $`M_s`$ other than label $`i`$, plus a mark of label 1. These part-1 marks may coincide between different families.

We will use two supplies of representatives, always taken from the original distinct tree components of [MULTI.md](MULTI.md).

* For each $`i`$ there are representatives in part $`f(i)`$ with contacts $`i,f(i)`$ and all but $`O_r(m^3p^m)`$ words on the $`q`$ labels outside $`i,f(i)`$.
* For every two distinct $`i,j\ge2`$ among the active labels there are representatives in part 1 seeing $`z_1,z_i,z_j`$, missing both marks $`i,j`$ in one row and one letter outside $`1,i,j`$ everywhere else. All but $`O_r(p^m)`$ of the $`mp^{m-1}`$ choices occur. This follows by comparing $`\Pi\ge kq^m+J-O_r(m^2)`$ to the upper bound of [STAR.md, Section 3](STAR.md#3-counting-the-users-with-a-double-omission), where each such choice can contribute at most once.

Consequently either supply can avoid any bounded list of marks as omissions provided the list contains no whole row of its respective $`q`$ or $`p`$ letters. For the second supply choose the double omission in an untouched row. This leaves at least a constant fraction of the choices in either case, and we can avoid the components of a bounded number of specified users as well.

**Second recipients.** Write $`B_i`$ for the $`q`$ labels outside $`i,f(i)`$. Any user outside $`i,f(i)`$ seeing $`z_i`$ must miss a mark from $`B_i`$ outside its own label in each row. Otherwise complete a forbidden clique with the marks of those $`p`$ labels, a representative from the first supply omitting the user's label in this row, an ordinary single in $`i`$ seeing these marks and the pivot. The representative can avoid the user's component. We call this a secondary contact.

**Discarding small families.** We may discard total weight $`O_r(L_0)`$ throughout. Each counted user has at least two contacts and misses a mark of $`M_s`$ in every row. Indeed this follows from contact 1, from any contact for a part-1 user, or from a secondary contact with $`i\ge2`$, covering all cases.

For $`t`$ contacts and $`m+a`$ cross omissions to marks, $`0\le a\le t-2`$. Pick one omitted central mark per row and record the $`a`$ spare marks in $`O_r(m^a)`$ ways. These spare marks meet at most $`ta`$ rows among the contact families, even if part-1 marks belong to several families. In all other rows the chosen central omission must avoid the user's part and all contact labels. Indeed each $`E_{is}`$ at a contact must contain a cross omission, and chosen central marks of other rows cannot lie there.

Consequently four or more contacts, or three contacts outside the user's own label, give only $`O_r(L_0)`$ weight. For four contacts there are at most two spare marks and at most $`r-4=p-1`$ choices in each ordinary row. For five or more there are at most $`p-2`$ choices, absorbing any polynomial factor. For three outside the user's part there are at most $`p-1`$ choices and one spare mark. This uses bounded multiplicity.

For two contacts there are exactly $`m`$ mark omissions and no missing user pair. For three, the possibilities are weight two with no extra omission, or weight one with one extra mark or user omission beyond $`m`$ marks.

**Central users.** Those with a pair $`1,i`$ of contacts and exactly $`m`$ omitted marks have words on $`B_i`$. When all three contacts $`1,i,j`$ occur, either there is an omission outside $`1,i,j`$ in every row, or there is the special double omission of the second supply. In the first case there cannot be any further cross omission. Indeed adding it would give a forbidden clique in which the user could be replaced using the second supply. All its pivots are among $`1,i,j`$, and the retained omissions prevent a whole row of the $`p`$ letters. The same replacement proves that a user seeing just $`i,j`$ is impossible and that a pair $`1,i`$ word avoiding $`j`$ must have the $`j`$ contact too. These arguments do not require independent pivots.

It follows that the central contribution is at most

```math
                         (k-1)q^m+J .
```

Discard ordinary words avoiding three or more foreign active labels, only $`O_r((p-1)^m)`$ types. Charge each remaining ordinary word once per foreign pivot it sees. Two different users cannot claim the same word for the same pivot, by the compulsory contacts just proved and the absence of other omissions. The special words contribute at most $`J`$.

**Remaining users.** For every label $`j\ge3`$ let $`P_j`$ be all labels outside $`1,2,j`$. The following list is exhaustive up to discarded weight.

* The primary users in part 2 with just $`1,2`$ have $`q^m`$ possible words on $`B_1`$.
* For $`i\ge3`$ a secondary user of $`z_i`$ in part $`a\ge3`$, $`a\ne i`$, has contacts $`a,i`$ and a word on the $`p`$ labels outside $`1,i,a`$.
* For $`j\ge3`$ consider part 2 with a secondary contact $`j`$, or part $`j`$ with a secondary contact 1 or 2. The contacts are a pair or all three from $`\{1,2,j\}`$, omitting unavailable pivots for inactive $`j`$. There is one base omission in every row from $`P_j`$. Choose any one such omission when there is a choice. Only the three-contact users can have a further omission.

To check the list, a secondary contact $`i\ge3`$ at $`a\ge3`$ requires omissions outside $`1,i,a`$. If a further contact other than $`a`$ occurs, it excludes another of these letters in all but at most one row for that contact. In particular contact 1 forces avoidance of label 2 by the secondary condition. This gives negligible weight. All other nonprimary cases lie in the last bullet. A further contact outside $`\{1,2,j\}`$ there again excludes a letter of $`P_j`$ except in at most one row. Once the spare mark is recorded, the exceptional rows are determined up to a bounded list as above.

## 4. One word and its possible copies

For active $`j\ge3`$ fix a word on $`P_j`$ in part 2 or part $`j`$. Include primary users of that word in part 2. Consider the counted users with two or three contacts from $`\{1,2,j\}`$ and that base word. This is a local group, consisting of users in a **single** part.

Recall that $`z_1,z_2`$ are nonadjacent. If adjacent, choose first-supply representatives in parts 1 and 2 omitting the same prescribed letter in one row. The other $`q-1`$ common marks of that row with the representatives and both pivots give a forbidden clique.

**Two-contact users.** There are at most two in this group, and at most one if $`z_j`$ sees neither $`z_1`$ nor $`z_2`$. Indeed each contact pair gives at most one user. For two different pairs, add the missing third pivot at the first user. In the resulting forbidden clique the other user can replace the first unless the clique uses both pivots on which the pairs differ. This requires those pivots to be adjacent. In particular pairs $`1,j`$ and $`2,j`$ cannot coexist.

**Three-contact users.** If there is one with no further omission, it can replace every other member on addition of its missing pivot or extra cross pair. Thus it is alone, of weight two. Otherwise each three-contact user has weight one and misses one extra vertex beyond the base word. These extra vertices are distinct since the users are single. There are at most $`p`$ such users.

To prove this last bound, add the extra missing edge at one such user. In the resulting forbidden clique, every other such user could replace it unless its extra vertex is also in the clique. Hence all extra vertices are among the other part vertices of this clique. Further, substitution shows that **each** of the users would give the same forbidden clique on adding its own extra edge.

If there is just one pivot $`z_i`$ in the clique, its labels $`i,f(i)`$ cannot include the group's part. Otherwise an ordinary single or a first-supply representative could replace the group user, since the base word still prevents a whole required set. Nor can a vertex in either of these two parts be an extra vertex. In that user's clique replace the extra vertex by the same ordinary single or first-supply representative. The remaining marks contain no whole required set, because the group user misses a letter of $`P_j`$ in each row and $`P_j\subseteq B_i`$. This gives a forbidden clique before addition. Thus only $`p`$ labels are possible.

If there are two pivots, they are $`z_j`$ and either $`z_1`$ or $`z_2`$. If label 1 is absent among the other part vertices, replace the pivot different from $`z_j`$ by a first-supply representative in part 1 seeing $`z_j`$. Choose it outside the components of all the users in the clique and all the alternative copies, already bounded in number by the clique size. This gives a one-pivot clique of the kind just treated, so the same bound follows. If label 1 does occur it cannot be an extra vertex. Replace it by a representative in part 1 seeing both pivots, from the first supply for $`z_1,z_j`$ and the second for $`z_2,z_j`$. In either case the base omissions prevent a whole row of the relevant letters among the marks. As throughout, avoid the components of the other users. At most $`r-3=p`$ possible extra vertices remain besides the group user and label 1. This proves the claim on copies.

Consequently each group has weight at most $`p+2`$, or $`p+1`$ if $`z_j`$ sees neither other pivot. Inactive labels $`j`$ have no such triples and need only a bound of one in part $`j`$.

## 5. Concentration and competing labels

For each pivot $`z_i`$ one can choose a label $`g_i\in B_i`$ outside which counted secondary users of that pivot have negligible total weight. To see this, in each row use the labels $`B_i`$ as vertices. Draw $`a\to l`$ if a counted secondary user in part $`a`$ misses just the mark $`l`$ among the cross marks on $`B_i`$ in that row. This graph is acyclic. For a directed cycle, take one such user at each cycle label, the marks of the other labels of $`B_i`$ and a first-supply representative in part $`f(i)`$ omitting a cycle letter there. Add an ordinary single of $`i`$ and the pivot. The users are mutually adjacent across parts, and the representative can avoid their components, giving a forbidden clique.

Fix a part $`a\in B_i`$. For each secondary user in that part record a base word on the $`p`$ labels $`B_i\setminus\{a\}`$. Any prescribed word contributes $`O_r(1)`$ weight, by the group bound of Section 4 or uniqueness for a fixed contact pair. This bound holds with any choice of base omission when two are possible.

Choose a topological order per row. In any row where $`a`$ is not first one predecessor is forbidden as the sole omitted letter. Even a user with two omissions there can choose a different letter for its base word. Thus if $`a`$ is not first in $`u`$ rows, its weight is

```math
                   O_r(p^{m-u}(p-1)^u).
```

Choose $`g_i`$ occurring first most often. Any other label is not first in at least half the rows and gives weight $`o(p^m)`$. We first use this coarse error, then sharpen it at the end of Section 6.

We will also use the following two restrictions on the groups in Section 4.

* If $`z_1,z_j`$ are adjacent, part $`j`$ has no counted three-contact user in that group. Choose a row where it has just its base letter as a cross omission among the central marks. A first-supply representative in part 1 seeing $`z_j`$ can omit the same letter and see the user. Add both pivots and the other $`q-1`$ common marks of this row.
* If $`z_2,z_j`$ are adjacent, in at least one of parts 2 and $`j`$ the three-contact users in these groups have total weight $`O_r(L_0)`$. In each row the possible base letters for the two parts, restricted to users with no further omission among the $`P_j`$ marks of $`M_s`$ in that row, must be disjoint. Otherwise choose one user of each part with that common omitted letter, the other $`p-1`$ marks on $`P_j`$ there, both pivots and a second-supply representative seeing all of them. This is a forbidden clique. If either part realizes all $`p`$ letters in two rows the other part has no such users, since each has at most one exceptional row. Otherwise in each part there are at most $`p-1`$ choices per row except in one fixed row and one possible exceptional row per user. By the word bound this gives $`O_r(m(p-1)^m)`$ weight on each side.

## 6. Adding the bounds

Retain the central bound $`(k-1)q^m+J`$. For the remainder reserve $`q^m`$ for primary words in part 2 and measure all further contributions in units of $`p^m`$, allowing total error $`o(p^m)`$ in the original count for now.

For each active $`i\ge3`$ let $`c_i`$ denote the total weight of secondary users of $`z_i`$ **together with** primary words in part 2 on $`P_i`$, divided by $`p^m`$ and reduced by one. This subtraction accounts for the reservation. It is valid up to the stated error because the $`k-2`$ sets of $`p^m`$ primary words have pairwise intersections of size $`(p-1)^m`$. Indeed at most $`q^m-(k-2)p^m+O_r((p-1)^m)`$ primary words lie outside their union.

If $`g_i\ne2`$, only one secondary part, with at most $`p^m`$ two-contact words, matters. This gives $`c_i\le1`$. Otherwise the group bound of Section 4 gives $`c_i\le p+1`$, or $`c_i\le p`$ if neither $`z_1`$ nor $`z_2`$ sees $`z_i`$. If the three-contact contribution from the part-2 groups for $`i`$ is negligible, then $`c_i\le1`$ also when $`g_i=2`$.

Let $`c_*`$ count in the same units the secondary users of $`z_1`$ or $`z_2`$, counting each user only once with its weight. These are the groups in parts $`j\ge3`$, disjoint from the users counted for the $`c_i`$. If $`g_1\ne g_2`$, each of these targets admits only one relevant contact pair and $`c_*\le2`$. When both targets are an inactive label, $`c_*\le1`$. Thus in either case

```math
               c_*+\sum_{i=3}^k c_i \le 2+(k-2)(p+1)
                                  \le (k-1)p+k-2 .
```

Suppose now $`g_1=g_2=j`$ is active. We claim $`c_*+c_j\le2p+1`$.

* With neither pivot edge to $`z_j`$, Section 4 gives $`c_*\le p+1`$ and $`c_j\le p`$.
* With either edge, Section 5 shows the three-contact weight is negligible in at least one of the two parts. Thus either $`c_*\le2`$ and $`c_j\le p+1`$, or $`c_*\le p+2`$ and $`c_j\le1`$. In either case $`p+3\le2p+1`$.

This proves the claim. The remaining $`k-3`$ pivots contribute at most $`(k-3)(p+1)`$. Adding yields the same coefficient $`(k-1)p+k-2`$.

**Sharper error.** The construction and (4) of [MULTI.md](MULTI.md) give $`\Pi\ge kq^m+J+K-o(p^m)`$, so this coefficient must be achieved up to $`o(1)`$. Each pivot must therefore have at least $`p^m/3`$ counted secondary weight for large $`m`$.

* If $`i\ge3`$ were below this threshold, then $`c_i\le1/3`$ since the primary words contribute at most one unit. Even giving $`c_*`$ its absolute bound $`p+2`$ and every other $`c_j`$ the bound $`p+1`$ leaves a strict gap.
* If 1 or 2 were below the threshold, then $`c_*\le1+1/3`$, since users seeing the other of these two pivots alone among them have only one relevant contact pair at its chosen target. Giving each $`c_i`$ the bound $`p+1`$ again leaves a strict gap.

Thus for every $`i`$ the part $`g_i`$ supplies $`\Omega_r(p^m)`$ secondary weight. By the word bound in Section 5 it is first in all but $`O_r(1)`$ rows. Every other secondary part contributes only $`O_r((p-1)^m)`$ for that pivot by the same bound. This upgrades the sole coarse error. Repeating the preceding addition with total error $`O_r(L_0)`$ now gives

```math
                \Pi\le kq^m+J+K+O_r(m^2(p-1)^m).
```

The edge budget and the construction now prove the theorem.

**Necessary pivot edges.** If the two main second recipients $`g_1,g_2`$ differ or agree at an inactive label, every $`c_i`$ must reach $`p+1`$ up to $`o(1)`$, since even the bound with all these maxima is at most the required coefficient. Otherwise $`g_1=g_2=j`$ is active and every $`c_i`$ with $`i\ne j`$ must reach $`p+1`$ up to $`o(1)`$. Each such maximum requires $`g_i=2`$ and adjacency of $`z_i`$ to at least one of $`z_1,z_2`$. This proves the lower bound of $`k-3`$.

For $`p\ge3`$, the inequality $`2+(k-2)(p+1)\le(k-1)p+k-2`$ is strict, as is $`p+3\le2p+1`$. Thus there must be a common active $`j`$, with $`z_j`$ adjacent to neither of the two pivots. Necessarily $`c_j`$ reaches $`p`$ up to $`o(1)`$, giving $`g_j=2`$ as well.

## Checks and limits

Run `python3 -I -B check_next.py` with assertions enabled. The [checker](check_next.py) builds 38 graphs in ranks five through eight. It checks the edge formula, exclusion of forbidden cliques, distinct neighborhoods of nonauxiliary users, and blocking cliques at 212,241 prescribed missing edges. Two examples use the exact budget and an even allocation at $`\alpha=k/5`$ and $`n=5\cdot 4^m`$. Their parameters $`(k,m,n)`$ are $`(3,5,5120)`$ and $`(4,6,20480)`$. The checker also maximizes the relaxed local constraints of Sections 4–6 for all 403 pairs $`5\le r\le30`$, $`3\le k\le r`$. Each maximum agrees with the coefficient in $`K`$.

The auxiliary groups, refinements of the counting argument and checker benefited from separate Codex reviews. These finite checks concern the initial construction and the coefficient arithmetic. They do not establish optimality at the sample orders. The new graph arguments and asymptotics are written proofs without Lean verification. Exact integer values in this range remain open.
