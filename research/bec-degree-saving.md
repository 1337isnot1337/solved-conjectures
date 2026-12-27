# Saving a fixed fraction of the degeneracy term in graph packing

OpenAI Codex and Cinna Davis, 27 December 2026

Let $`H,G`$ be simple graphs of order $`n`$, with maximum degrees at most $`a,b`$, respectively. Suppose $`H`$ is $`d`$-degenerate, meaning that every nonempty subgraph has a vertex of degree at most $`d`$. A packing is a bijection mapping edges of $`H`$ to nonedges of $`G`$.

**Theorem.** If $`2\le d\le a\le8d`$, $`b\ge10^{17}`$ and
```math
 n\ge (a+(1-10^{-20})d)b,
```
then $`H,G`$ pack.

The point of the argument is a gain proportional to $`db`$ in the elementary bound $`(a+d)b`$. The constants are chosen for slack. This is a restricted result. It does not settle the Bollobás–Eldridge–Catlin conjecture or assert priority over all asymptotic embedding results.

Write $`\epsilon=10^{-20}`$, $`k=\epsilon db`$, $`\eta=10^{-16}`$, $`\tau=10^{-9}`$ and $`\delta=10^{-8}`$. We use the weighted graph lemma proved below, with $`\xi=10^{-5}`$.

## A large set of positions with few internal edges

Suppose there is no packing. Delete edges of $`H`$ until it is minimal with this property. Choose a vertex $`u`$ of minimum positive degree $`r\le d`$ in the remaining $`H`$, and write $`A=N_H(u)`$. By deleting and restoring one edge at $`u`$, choose a bijection $`f`$ with sole conflict $`uv`$. The vertices of $`H`$ are labels and those of $`G`$ are positions. Call such a bijection a state, allowing $`v\in A`$ to vary.

At any state write $`p=f(u)`$, $`B=\bigcup_{i\in A}N_G(f(i))`$, $`T=f^{-1}(N_G(p))`$. Put
```math
 s_x=|N_G(f(x))\cap f(A)|,\qquad t_x=|N_H(x)\cap T|.
```
Here $`s_u=t_u=1`$, and $`s_x+t_x\ge1`$ for $`x\ne u,v`$, since otherwise exchanging $`u,x`$ would pack. A possible edge $`ux`$ keeps its old pair of positions. Define
```math
 E=s_v+t_v+\sum_{x\ne u,v}(s_x+t_x-1).
```
The three nonnegative terms on the left in
```math
 \left(db-\sum_xs_x\right)+\left(ab-\sum_xt_x\right)+E=(a+d)b-n\le k
 \tag{1}
```
bound all losses. In particular $`n\le(a+d)b`$, $`|B|\ge db-k`$, $`|T|\ge b-k/a`$, and all incidences counted by $`t_x`$ at labels on $`B`$ other than $`u`$ together cost at most $`k`$.

Return to the original state. Set $`L=\{x\notin A\cup\{u\}:s_x=1,t_x=0\}`$. We have $`|L|\ge db-2k-d-1`$, since every repeated position costs at least one and accounts for at most twice its excess in incidences. Each $`i\in L`$ can exchange with $`u`$ to give another state with $`f(A)`$ unchanged. After this, at most $`k`$ other members $`j`$ of $`L`$ fail the test $`t_j=0`$. If both orders of this test succeed, transposing $`i,j`$ directly in the original bijection preserves its sole conflict. Indeed each can enter the other's position without conflict with fixed labels, neither is adjacent to $`u`$ in $`H`$ and their own edge, if present, keeps the same positions. Thus at most $`k|L|`$ unordered pairs in $`L`$ fail as direct transpositions.

Retain the members $`M`$ of $`L`$ with at most $`|L|/100`$ failed direct transpositions, thereby discarding at most $`200k`$ labels. Write $`C=f(M)`$, $`m=|C|`$, $`P=B\setminus C`$, and $`W=f^{-1}(V(G)\setminus B)`$. We have
```math
 |P|\le\eta db,\qquad (1-\eta)db\le m\le db,\qquad |W|\le ab+k.
 \tag{2}
```
Indeed $`202k+d+1\le\eta db`$. The position $`p`$ lies in $`P`$.

For $`q\in C`$ let $`f_q`$ be the state after moving $`u`$ to $`q`$ by a transposition. Put $`f_p=f`$, and in each case $`T_q=f_q^{-1}(N_G(q))`$. We claim
```math
 |N_G(q)\cap C|\le 3\epsilon b\qquad(q\in C\cup\{p\}).
 \tag{3}
```
Fix $`q`$ and $`i\in M`$ with $`f(i)\in N_G(q)`$. We show that $`i`$ cannot be the unique member of $`T_q`$ adjacent in $`H`$ to any $`x\in W`$ other than the current conflicting neighbor of $`u`$.

Otherwise first exchange $`i`$ with a label $`j\in M`$ in the original placement. Require this to be a successful direct transposition, and take $`f(j)\notin N_G(q)\cup\{q\}`$ and $`j`$ nonadjacent to $`x`$. When $`q\ne p`$ also require $`j`$ nonadjacent to the original occupant of $`q`$. At most $`|L|/100+b+1+2a`$ candidates are forbidden, less than $`m`$ by (2). Now make the original move of $`u`$ to $`q`$ if needed. The old occupant of $`q`$ can still go to $`p`$, since it is nonadjacent to $`i`$ by the original packing away from $`u`$ and to $`j`$ by choice. The same conflict remains. But $`T_q`$ has lost $`i`$ and gained $`j`$, so $`x`$ has $`s_x=t_x=0`$, impossible. This also proves the claim concerning unique coverage when $`q=p`$.

Consequently the members of $`T_q`$ coming from $`N_G(q)\cap C`$ have total degree in $`H`$ at most $`2k`$. Incidences at labels on $`B`$ other than $`u`$, and at the conflicting neighbor, are charged in (1). None reaches $`u`$. At every other label, incidences from these members require multiplicity at least two, and twice the excess pays for all such incidences. The sum of the deficits from $`a`$ among the degrees in $`T_q`$ is at most $`k`$. This proves (3) since $`a\ge d`$.

## Extracting a weighted graph

For each label $`i`$ write
```math
 D_i=N_G(f(i))\cap C,\qquad \alpha_i=|D_i|/b .
```
The sum of all weights is at most $`m`$ and at least $`(1-\epsilon)m`$, by counting the degrees at the positions $`q\in C`$ and applying $`|T_q|\ge b-k/a`$. The weights on $`M`$ sum to at most $`3\epsilon m`$ by (3). Those on $`f^{-1}(P)`$ sum to at most $`|P|`$.

For $`x\in W\setminus A`$ put $`c_x(q)=|N_H(x)\cap f^{-1}(N_G(q))|`$ for $`q\in C`$. This is the count in the original placement. At state $`f_q`$ the label $`x`$ has $`s_x=0`$ and must have $`t_x\ge1`$. The move to $`q`$ cannot decrease the count, since the only label possibly lost from the set in its definition is $`u`$. It can increase it only if $`x`$ is adjacent to the original occupant of $`q`$. Thus
```math
 \sum_{i\in N_H(x)}\alpha_i\ge (m-a)/b,\qquad
 \sum_{q\in C}\sum_{x\in W\setminus A}(c_x(q)-1)_+\le km .
 \tag{4}
```
Since weights on $`M`$ are at most $`3\epsilon`$, every $`x\in W\setminus A`$ has at most
```math
 a-(m-a)/b+3\epsilon a\le a-d+10^{-12}d
 \tag{5}
```
neighbors in $`M`$.

For a vertex $`i`$ write $`d_W(i)=|N_H(i)\cap W|`$. We also need
```math
 \sum_{i\in W}\alpha_i(a-d_W(i))\le 2km/b+a|P|.
 \tag{6}
```
For each $`q\in C`$ the labels of $`W`$ whose positions are adjacent to $`q`$ still belong to $`T_q`$ after the move. Their deficits from $`a`$ sum to at most $`k`$, and their total number of neighbors in $`M`$ is at most $`k`$, since all labels of $`M`$ still lie on $`B`$ and none is $`u`$. Sum over $`q`$ and divide by $`b`$. Edges from $`W`$ to labels originally on $`P`$ contribute at most $`a|P|`$.

Retain in $`K`$ the labels $`i\in W\setminus A`$ satisfying
```math
 \alpha_i\ge\tau,\qquad d_W(i)\ge (1-\delta)a,\qquad |N_G(f(i))\cap P|\le\delta b .
```
The total weight lost from all labels outside $`K`$ is at most $`10^{-7}db`$. In fact it is at most
```math
 3\epsilon m+|P|+d+\tau|W|+
 (2km/b+a|P|)/(\delta a)+|P|/\delta .
```
The final term counts the vertices failing the last condition by the degree bound in $`G`$. Consequently $`S=\sum_{i\in K}\alpha_i\ge (1-2\cdot10^{-7})db`$, and $`N=|K|\ge S`$.

Apply the weighted graph lemma to $`J=H[K]`$. For its first hypothesis, each edge of $`H[W]`$ meets $`K`$ at most once except for the edges of $`J`$. Hence
```math
 e(J)\ge (1-\delta)aN-d|W|\ge a(N-S)-10^{-5}aN
```
by (2) and the lower bound for $`S`$. For $`h_x=\sum_{i\in N_J(x)}\alpha_i`$ the sum of deficits $`(d-h_x)_+`$ is at most
```math
 N(d-(m-a)/b)+10^{-7}adb
```
by (4), as each omitted weight is charged at most $`a`$ times. The sum of positive excesses $`(h_x-d)_+`$ is at most $`km/b`$ by (4) and $`m\le db`$. Together these are less than $`10^{-5}dN`$.

## Choosing three labels and three destinations

Call a label $`i\in K`$ good if $`(1-\alpha_i)(a-d)\le0.999d`$. The lemma gives at least $`10^{-3}dN`$ edges of $`J`$ with both ends good. For an ordered edge $`x,i`$ call a position $`q\in D_i`$ private for $`x,i`$ when $`c_x(q)=1`$. For all but at most $`4km/(\tau b)`$ ordered edges there are at least $`\tau b/2`$ private positions. Indeed for each exception, more than $`\tau b/2`$ incidences from this edge have multiplicity at least two. Twice the total excess in (4) pays for all of these.

Fewer than $`10^{-4}N`$ vertices have $`h_i\lt 0.9d`$, and at most $`40km/(\tau bd)`$ receive more than $`0.1d`$ exceptional ordered edges, counting $`i`$ as the receiving end of $`x,i`$. Delete all edges incident to either kind of vertex and also all edges with one of their orders exceptional. This loses at most
```math
 a(10^{-4}N+40km/(\tau bd))+4km/(\tau b)\lt 10^{-3}dN
```
edges. Choose a surviving edge $`v,z`$ with good ends, using $`v`$ now for this new label. The original graph $`J`$ has at least $`0.8d>1`$ neighbors of $`v`$ with a nonexceptional order toward $`v`$. Choose $`x\ne z`$ among them. Prescribe for $`x,z,v`$ three different pairwise nonadjacent positions in $`C`$ private respectively for $`x,v`$ and $`z,v`$ and $`v,z`$. We can choose them successively by (3), since $`\tau b/2>2+6\epsilon b`$.

We will move $`u`$ to $`f(x)`$, these three labels into $`C`$, and three labels from $`M`$ to $`f(v),f(z),p`$. The move of $`u`$ is safe against the unchanged labels since $`x\in W`$. None of the other three is in $`A`$, and their private positions avoid all conflicts with unchanged labels outside $`C`$.

For the old position $`f(v)`$, the number of labels in $`M`$ excluded by its original neighbors outside $`C`$ is at most
```math
 (1-\alpha_v)b(a-d+10^{-12}d)+\delta ba .
```
Indeed those neighbors on $`P`$ cost at most $`\delta ba`$. The others have labels in $`W\setminus A`$ since $`v\in W`$, and we apply (5). By goodness and (2) more than $`0.0009db`$ choices remain. The same holds for $`f(z)`$. Every member of $`M`$ can move to $`p`$ against the original fixed labels. Choose three distinct such labels $`y,y',r_0`$ for $`f(v),f(z),p`$ respectively, nonadjacent to each other and to $`x,z,v`$ in $`H`$. When $`d=2`$ also require $`y,y'`$ to have no common neighbor in $`H`$. The extra exclusions cost at most $`6(a+1)`$ per choice and, only when $`d=2`$, at most $`a^2\le256`$ more. None is adjacent to $`u`$. We thus have no conflicts among the prescribed labels or between them and unchanged labels outside $`C`$.

## Completing the assignment

Besides the prescribed labels, keep all unchanged labels outside $`C`$. Keep each remaining member of $`M`$ at its original position unless that position is prescribed or the label now conflicts with a prescribed label. At most $`6a+3`$ labels remain unassigned, with the same number of vacancies in $`C`$. Indeed the three prescribed sites in $`C`$ and the six changed labels other than $`u`$ suffice for this count, and $`u`$ is nonadjacent to every member of $`M`$.

While a label $`w`$ and a position $`q`$ are free, choose a still unmoved label $`s\in M`$ at its original site $`f(s)`$, move $`w`$ to that site and $`s`$ to $`q`$. We count the exclusions for $`s`$.

* At most $`2(6a+3)+6`$ members of $`M`$ are unavailable because they are unplaced, have moved or occupy prescribed sites. Each step uses only one previously unmoved label besides one initially unplaced label.
* To place $`w`$, at most $`|L|/100`$ sites fail the original direct transposition test with $`w`$. For any other choice, unchanged labels outside $`C`$ cause no conflict. The labels at $`f(v),f(z)`$ together forbid at most $`2b`$ sites, or $`b`$ for $`d=2`$ by our common-neighbor exclusion. The label at $`p`$ forbids at most $`3\epsilon b`$ by (3), and $`u`$ is nonadjacent to $`w`$. All currently assigned neighbors in $`C`$ together forbid at most $`3\epsilon ab`$ sites.
* To place $`s`$ at $`q`$ against unchanged labels outside $`C`$, at most $`k`$ candidates fail. Indeed at state $`f_q`$, all members of $`M`$ have images in $`B`$, so the incidences $`t_s`$ at these labels total at most $`k`$ by (1). All unchanged labels outside $`C`$ in the current placement were also fixed in $`f_q`$. The new occupants outside $`C`$ rule out at most $`4a`$ more labels. The current neighbors of $`q`$ in $`C`$ rule out at most $`3\epsilon ab`$ by (3). Discard at most $`a`$ labels adjacent to $`w`$.

This total is less than $`m`$ by (2). In particular the term $`2b`$ when $`d\ge3`$, or $`b`$ when $`d=2`$, is at most $`2db/3`$, and all other losses together are less than $`0.02db`$. The two assignments introduce no conflict. Repetition gives a packing, a contradiction. $`\square`$

## A weighted graph lemma

Suppose $`2\le d\le a\le8d`$, and let $`J`$ be a nonempty $`d`$-degenerate graph of order $`N`$ and maximum degree at most $`a`$. At each vertex $`i`$ choose a weight $`0\lt \alpha_i\le1`$. Write
```math
 h_i=\sum_{j\in N_J(i)}\alpha_j,\qquad
 D=\sum_i(1-\alpha_i),\qquad e=e(J).
```
Suppose, for $`\xi=10^{-5}`$, that
```math
 aD\le e+\xi aN,\qquad \sum_i|h_i-d|\le\xi dN.
 \tag{W1}
```
Then at least $`10^{-3}dN`$ edges have both ends satisfying
```math
 (1-\alpha_i)(a-d)\le(1-10^{-3})d.
 \tag{W2}
```

**Proof.** We have $`e\le dN`$ by degeneracy. If $`a-d\le0.999d`$, every vertex meets (W2), and $`2e\ge\sum_i h_i\ge(1-\xi)dN`$. Otherwise put
```math
 \sigma=0.999d/(a-d),\qquad \beta=1-\sigma .
```
Let $`U=\{i:\alpha_i>\beta\}`$ and $`V`$ be its complement. Set $`u=|U|`$, $`v=|V|`$, $`F=e(J[U])`$, $`P=D-\sigma v`$. Thus $`P`$ is nonnegative and includes the entire deficit on $`U`$. We prove that $`F\ge10^{-3}dN`$.

The cross terms in $`\sum_{i\in U}\alpha_i h_i`$ and $`\sum_{i\in V}\alpha_i h_i`$ agree. The contribution from edges within $`U`$ is at most $`2F`$. By (W1),
```math
 d(u-P)\le d\beta v+\xi dN+2F.
 \tag{W3}
```
Also $`\sum_{i\in U}h_i`$ is at least $`du-\xi dN`$ but at most $`2F+\beta e(U,V)`$, where $`e(U,V)`$ counts crossing edges. Since $`1/\beta\ge 1+\sigma`$, the sum of degrees on $`V`$ satisfies
```math
 \sum_{i\in V}d_J(i)\le 2dN-(1+\sigma)(du-\xi dN-2F).
 \tag{W4}
```
This holds even if the term in parentheses is negative. From the identity $`2e=\sum_i h_i+\sum_i(1-\alpha_i)d_J(i)`$ we obtain
```math
 2aD-2\xi aN\le2e\le(1+\xi)dN+\sigma\sum_{i\in V}d_J(i)+aP .
```
Insert (W4), divide by $`d`$ and collect coefficients of $`v,u,P`$. As $`a/d\le8`$ and $`\sigma(1+\sigma)\le2`$, this gives
```math
 0.998v-Cu+(a/d)P\le19\xi N+4F/d,
 \qquad C=1+\sigma-\sigma^2.
```
Here $`2\sigma(a/d-1)-1=0.998`$. Since $`1\le C\le1.25`$, substitution of (W3) now gives
```math
 (0.998-C\beta)v+(a/d-C)P\le21\xi N+6.5F/d .
```
We have $`C\beta=1-2\sigma^2+\sigma^3\le1-\sigma^2`$, and $`\sigma\ge0.999/7`$. Thus the coefficient of $`v`$ exceeds $`0.018`$, and the coefficient of $`P`$ exceeds $`0.74`$. By (W3),
```math
 2v+P\ge (1-\xi)N-2F/d .
```
Combining gives $`0.009((1-\xi)N-2F/d)\le21\xi N+6.5F/d`$, which implies $`F\ge10^{-3}dN`$. $`\square`$

## Proof checks and scope

This is part of the [graph packing campaign](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-8107795822). Three independent Codex readers checked the written proof on 27 December 2026, covering the exchange estimates through the hypotheses of the weighted lemma, the final placement and the weighted lemma itself. The argument gives a small explicit gain in a degeneracy bound. It leaves a gap to the maximum-degree conjecture. See also the [status of the asymptotic maximum-degree problem](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-8107795822) and the [earlier argument for small degeneracy](https://github.com/1337isnot1337/solved-conjectures/blob/749493c47a747511318902259f598e2448bbf890/research/bec-finite-switching.md).
