# Arbitrarily long losing intervals in the vertex coloring game

**Theorem.** Let $k,L$ be integers with $6\le k\lt L$. There is a finite connected simple graph $G$ with
```math
\chi(G)=\chi_g(G)=k
```
on which Bob wins with **every** palette size $\ell$ satisfying $k\lt\ell\le L$.

Here $\chi_g$ is the least number of colors with which Alice wins. The board starts empty. Alice moves first. On a turn the player chooses any blank vertex and gives it any color absent from its colored neighbors. Completion wins for Alice. A blank vertex with no available color wins for Bob. There are no passes, lists or prescribed moves in the theorem.

This answers both [Zhu's Question 1 on p. 255](https://www.sciencedirect.com/science/article/pii/S0095895698918780/pdf#page=11) and [the companion question on p. 256](https://www.sciencedirect.com/science/article/pii/S0095895698918780/pdf#page=12) negatively. It also answers [Hollom's Questions 1.1 and 1.2](https://doi.org/10.1016/j.dam.2024.01.007). Already $L=k+1$ gives a failure of monotonicity. For a fixed $k\ge 6$ no other single number of colors works for all graphs of game chromatic number $k$. Fewer colors cannot suffice by definition, and any proposed larger number can be taken as $L$. In particular there is no uniform threshold above which Alice always wins. The graph depends on $L$.

For instance $k=6$ and $L=7$ give a graph on 4,325 vertices. The proof first constructs a position right after one possible opening. Two kinds of vertices can reserve a color for opposite sides of the construction. In the critical case Alice has just enough of them to deal with all $k-3$ remaining colors. With a larger palette Bob can leave a color unreserved. A binary tree lets him remove the other unwanted colors without letting Alice spoil the copy he will use.

## 1. A board after one opening

Set $m=k-3$ and $h=L-4$. We describe a graph $F$ with Bob to move. Color 0 is initially forbidden exactly on a specified independent set $W$. Think of an already colored vertex outside $F$, adjacent just to $W$. No other initial restriction is imposed.

A **leaf** of the construction contains the following fourteen vertices.

- Its core is a complete bipartite graph with parts $X,Y$ of sizes three and seven.
- Split six vertices of $Y$ into three pairs. There is one additional vertex of $Y$.
- There are four satellites. One sees all three vertices of $X$. Each of the other three sees a different pair in $Y$.

Make a complete binary tree with all leaves at depth $h$, replacing each leaf by such a graph. At each internal node put a single vertex adjacent to every core vertex in the leaves below it. In particular internal vertices are **not** adjacent to each other. Take $2k$ separate trees.

Add the following $2m+4=2k-2$ vertices, called the controls.

| Set | Size | Neighbors |
| --- | --- | --- |
| $U$ | 3 | All of $W$ |
| $A$ | $m$ | Every satellite and $b$ |
| $B$ | $m$ | All core vertices and all of $U$ |
| $`\{b\}`$ | 1 | All core vertices, all of $U$ and all of $A$ |

Here $W$ consists of all satellites, all internal vertices, $B$ and $b$. These specifications are simultaneous. There are no other edges. In particular $A$ misses $B$ and the internal vertices. Write $G$ for the final ordinary graph, constructed in Section 5.

A tree has $15\cdot 2^h-1$ vertices. Thus $F$ has $30k\cdot 2^h-2$ vertices, an even number.

We will use three elementary facts.

1. On $U$ and $A$, color 0 is always available before a vertex is played. Every blank core vertex has 0 available unless it has seen 0 in the opposite part of its core.
2. Call 0 and each color played on $U$ **protected**. No vertex of $W$ can use a protected color. At a blank core vertex the only possible obstruction to such a color is its use in the opposite part. In particular a protected color represented in a part is permanently available to every other vertex of that part.
3. Once $b$ has a color, this color is permanently available to every other blank vertex of $W$. Indeed $W$ is independent and each of its vertices has neighborhood contained in that of $b$.

## 2. Alice with $k$ colors

We give two defenses and then show how to reach one of them. A core is called safe when every blank in it has a permanently available color. For example it is safe if each part is complete or contains a protected color.

### 2.1. Three protected colors

Fix three protected colors. Suppose that just before a Bob turn every core is safe or has at most one of these three colors represented in it. We only need this assertion about the three fixed colors. Other protected colors can be ignored.

If a core acquires a second distinct one of the three colors on Bob’s move and is still unsafe, both colors must be on the same side. The opposite side has a blank, as otherwise the core is safe. Alice puts the third color there immediately. This makes the core safe. While at most two of the three colors occur, no blank in the core can be blocked. Each Bob move can require this reply in at most one core.

If $b$ is already colored this suffices. All noncore vertices have permanent choices by facts 1 and 3. On a free turn Alice can play there, in a safe core, or in any other core using a protected color. In the last case she represents the opposite side if one side is already represented and the opposite side is incomplete. If neither side is represented she can start either side. Thus her free move preserves the condition.

**Getting a color on $b$.** We may also start this defense with $b$ blank if at most four colors are forbidden there, counting the initial 0. These include all three fixed colors. Alice colors $b$ on her first free turn unless Bob has already colored it. Indeed a compulsory reply and the move requiring it both use fixed colors, so do not change this count. Every compulsory reply makes a core safe. Thus eventually a free turn comes, and even if Bob has just forbidden one more color, at most five are forbidden. Since $k\ge 6$, a choice remains. Every blank in $W$ also has a choice throughout this process by the neighborhood inclusion in fact 3.

### 2.2. Two protected colors and $m$ remaining colors

Suppose only $U$ and $b$ have been colored in $F$. The colors on $U$ are 0 and one nonzero color $p$, both used. Let the color at $b$ be $f$. The other $m$ colors form a set $C$. It is Bob's turn. Core vertices and $A$ now admit $`\{0,p\}\cup C`$. Satellites, internal vertices and $B$ admit $`\{f\}\cup C`$.

Say a color in $C$ is assigned if it has been used on $A$ or $B$. A color used on $A$ can no longer be used at any satellite. A color used on $B$ can no longer be used in any core. The two sets of assigned colors may overlap.

Maintain the following conditions before Bob's turns.

- If $r$ colors are unassigned, at least $r$ vertices are blank in **each** of $A,B$.
- No unassigned color has been played in a core or on a satellite.
- Every core color already played is permanently available to the rest of its part. In any started core, if just one part is represented, that part has used neither 0 nor $p$.

For the last condition, one may ignore a core as soon as it is safe by permanent representatives on both sides or by completion of a side and a permanent representative on the other. Initially all the conditions hold.

Here are Alice's replies.

- If Bob uses an unassigned color in a core, Alice plays it on a blank vertex of $A$. No satellite has used it. If he uses an unassigned color on a satellite, Alice plays it on a blank vertex of $B$. No core has used it. Neither $b$ nor $U$ interferes. In either case $r$ drops by one.
- If Bob plays in $A$ or $B$ without reducing a positive $r$, Alice plays any unassigned color in the other set. Such a vertex and color are legal by the first two conditions. If he reduces $r$ himself there is no compulsory response of this kind.
- On Bob's first use of 0 or $p$ in a core with the opposite side still unrepresented, Alice puts the other of 0 and $p$ on that opposite side. Both sides are now protected.

These replies cannot compete. The last reply is legal since neither of the two colors had occurred there before Bob's move. A previously represented part retains its color. Indeed a color from $C$ appearing in a core is assigned on $A$ by the end of the reply, since assignment on $B$ would have precluded that core move. No satellite can take it, and a neighbor of a representative, including every internal vertex seeing this core, cannot use it either.

An internal vertex may use an unassigned color without affecting this reasoning. It does not see a vertex of $A$ or $B$, and any core color already represented remains protected against it.

There is no risk of a block during the replies. Until both sides have permanent representatives, the first use of 0 or $p$ still leaves the other available in the opposite part. All vertices outside the cores have permanent choices.

On any free reply, if $r$ is positive Alice may assign another color in $A$. The counts allow this even if Bob has just assigned a color himself. Otherwise she can play any blank outside the untouched cores. She can use 0 on $A$, $f$ on the remaining vertices of $W$, or a permanent choice in a safe core. In a started core with just one represented part she may put 0 in the other part. There is always a blank outside the untouched cores when a reply is needed. The total number of blanks after Bob's move is odd, and each untouched core has ten vertices. This proves the defense.

### 2.3. Reaching a defense

A fresh color has not been used anywhere, counting 0 as used. The following opening takes at most three replies. We will use at most five distinct colors in all during this opening, so there is always a fresh color and no block. When entering Section 2.1 we check separately that if $b$ is blank, at most four colors are forbidden there.

**If Bob first uses 0 on $U$**, Alice plays a fresh $p$ on a second vertex of $U$. If Bob takes the last vertex there, Alice gives $b$ a fresh color. This gives Section 2.2 if Bob repeated 0 or $p$, and Section 2.1 otherwise. If Bob plays anywhere else, Alice takes the last vertex of $U$ with a fresh color. Now the three protected colors meet the condition of Section 2.1, with at most one move in any core. At most four colors have been used.

**If Bob first uses a nonzero color on $U$**, Alice puts a fresh color on another vertex of $U$. There are three protected colors counting 0, and no core has been touched. Use Section 2.1.

**If Bob starts outside $U$**, Alice puts a nonzero color $p$ on $U$. She copies Bob's color if he used a nonzero color outside $W$, which is legal as $W$ is still blank in this case. Otherwise she uses a fresh color. If $b$ is blank, the only colors forbidden there are now 0 and $p$. Indeed a move in $W$ cannot forbid a color there.

After Bob's second move at least one vertex of $U$ remains blank. Ordinarily Alice gives it a fresh $q$ and uses Section 2.1 with $0,p,q$. The two latest moves could have forbidden at most two more colors at $b$, and there have been at most five colors used including 0. As $q$ is fresh and there were at most two core moves, the only exception to the condition in Section 2.1 is that Bob used 0 and $p$, in either order, in the same part of one core. If he used them on opposite sides that core is safe.

**The exception.** There are two blanks in $U$ and only 0 and $p$ have been used. The three vertices of $X$ have identical neighborhoods, including outside the leaf. Hence a color played on one remains available to all others.

- If both Bob moves were in $X$, Alice fills the last vertex of $X$ with 0. After the next Bob move Alice takes a remaining vertex of $U$ with a fresh color $q$. Now $Y$ has $q$ permanently, since $X$ is complete without it.
- If both Bob moves were in $Y$, Alice puts a fresh $d$ on one vertex of $X$. This secures all of $X$ by the identical neighborhoods, and $Y$ already has 0. After the next Bob move Alice puts $q=d$ on a remaining vertex of $U$ unless Bob just used $d$ on $W$. In that case she takes a fresh $q$ instead.

In the second case Bob's intervening move and Alice's last move introduce at most one new color between them. Thus in both cases at most four colors have been used including 0. The exceptional core is safe and at most one other core has been touched. Apply Section 2.1 with $0,p,q$.

## 3. Bob with $\ell$ colors, $k\lt\ell\le L$

All restrictions again come just from the initial color 0 forbidden on $W$. We start over with $F$ blank. Bob first colors controls until they have all been played. The aim is to leave at most two protected colors and at least one nonzero color used on **no** control.

### 3.1. The $2k-2$ controls

Bob takes a blank vertex of $U$ with 0 whenever possible. Thus Alice can color at most one of the three, and the only possible protected color besides 0 is a single color $p$. If $b$ is colored, Bob can finish the remaining controls using 0 on $A$ and the color of $b$ on $B$.

We give the remaining rules for Bob turns with $U$ full and $b$ still blank. Keep track of whether Alice has played outside the controls, used 0, or used a nonzero color already on a control.

1. If there has been any such Alice move, Bob colors $b$ with any legal color.
2. Otherwise, if Alice has played on $B$, Bob puts the color from her first such move on $b$.
3. In the remaining case Bob plays on $B$ with a color Alice has played on $A$.

A block anywhere already wins, so the first rule is legal whenever play continues. For the second, Bob responds at the first opportunity after $U$ is full. No one has played outside the controls. All Alice moves to this point are in distinct nonzero colors, so her color on $B$ is absent from $A$ and $U$. Bob has used only 0 on $U$ and possibly repeated colors of $A$ on $B$. Thus this color is legal at $b$.

For the third rule, Alice has played only on $U$ and $A$, with at most one move on $U$. By the time $U$ is full and Bob is to move, Bob has taken at least two vertices of $U$. At this point the number of Alice moves on $A$ strictly exceeds the number of Bob moves on $B$, since the players have made equally many moves. Hence there is a color on $A$ and a blank on $B$, the sets having equal size. That color is absent from $U$ by distinctness and no core has been touched. The absence of edges between $A$ and $B$ is important here.

The rules introduce no new nonzero color on the controls by Bob except possibly once, in rule 1. Alice plays at most $k-1$ controls because Bob starts and plays only controls during this phase. If she has played outside the controls before the phase ends she plays at most $k-2$ controls. Indeed Bob then plays strictly more controls than she does and their total is even. A move using 0 or repeating an earlier control color also costs her one possible new nonzero color. Thus even in rule 1 the two players together use at most $k-1$ distinct nonzero colors on controls. Pick one of the $\ell-1\ge k$ nonzero colors absent from them and call it $v$.

### 3.2. Reaching a leaf

At the next Bob turn all controls have colors. This includes letting Alice move once if Bob colored the last control. She has played at most $2k-2$ moves, so at least one of the $2k$ trees is entirely untouched. Bob chooses one.

In its cores the available colors are exactly those missing from $B$ and $b$. There are at least $`\ell-(m+1)\ge 3`$ such colors. Keep 0 and $v$. Also keep the nonzero color $p$ on $U$ if it exists, since neither $B$ nor $b$ could use it. Otherwise call any third available color $p$ and keep it. In this last case $p$ need not be protected.

On successive turns Bob removes each other available color by playing it at the current internal vertex, starting at the root of the tree. Since the color of $b$ is already absent from the core, there are at most $`\ell-1-3\le L-4=h`$ colors to remove. Fill unused steps with the color at $b$. Each intended removal is legal because the color is absent from $U$ and the descendant cores are untouched. The filler color is legal by fact 3.

After each such move Alice can touch at most one child subtree. Bob goes to an untouched child. Previously colored internal vertices are not adjacent to the new internal vertex. At depth $h$ Bob has an untouched leaf with the desired core lists. All controls and all internal vertices meeting its cores are now colored. No exterior move can affect any list in the leaf, and conversely no move in it affects a blank outside.

At this Bob turn the outside blank count is even, since $F$ and the leaf both have even size. Bob answers every exterior move of Alice by an exterior move. Another exterior blank exists by parity, and either a legal move exists there or Bob has already won. Only finitely many such pairs can occur. It remains to win on the leaf.

## 4. The leaf attack

Every core vertex admits exactly $`\{0,p,v\}`$. The satellites all admit $v$ and the color of $b$, which is absent from the core. None admits 0. They may or may not admit $p$.

Bob puts $v$ on the satellite seeing $X$. Now $X$ has only $0,p$, while $Y$ still has $0,p,v$. We adapt the three-pair attack from the [earlier bipartite list construction](https://github.com/1337isnot1337/solved-conjectures/blob/af9c80442050108fde85ea1dd690002cde93acb0/research/zhu-coloring-game/groups.md).

If Alice immediately plays 0 or $p$ in a part, Bob gives another vertex of that part the other color. Doing this on $Y$ blocks $X$. Doing it on $X$ forces every vertex of $Y$ to take $v$. Alice cannot touch every pair and its satellite on her next move. Bob plays $v$ on the satellite of an untouched pair, blocking it.

Otherwise a delay means playing a satellite or using $v$ on $Y$. Bob answers Alice's first delay with $v$ on the satellite of an untouched pair. Those two vertices of $Y$ have to stay blank throughout the delays, since neither can use $v$.

To see that Bob can keep answering delays, count one unit for each untouched pair together with its satellite, and one for the extra vertex of $Y$. Initially there are four units. The first delay in a pair leaves either zero or two individual delays there.

- If the satellite takes $v$, none remains.
- If the satellite takes anything else, even $p$, both vertices can take $v$.
- If a vertex of the pair takes $v$, the other can take $v$ and the satellite can take the color of $b$.

The individual delays do not interfere. Each delay changes parity, so Bob receives an odd positive number of units after every Alice delay. He can answer until Alice must use 0 or $p$ in the core. He plays the other color in the same part. The three vertices of $X$ and the two reserved vertices of $Y$ all retained both 0 and $p$ throughout the delays. They supply the needed second blank and a vertex to block on the opposite side. This proves the larger-game win on $F$.

## 5. Removing the prescribed opening

Take three disjoint copies of $F$ and a new vertex $z$ adjacent to the three sets $W$ and to no other vertices of these copies. Add two disjoint cliques of order $k-1$, each completely joined to $z$ and with no other edges to the rest. This is $G$. It is connected, and has $90k\cdot 2^h+2k-7$ vertices. The argument uses the [earlier opening reduction](https://github.com/1337isnot1337/solved-conjectures/blob/af9c80442050108fde85ea1dd690002cde93acb0/research/zhu-coloring-game/README.md#one-prescribed-vertex).

With $k$ colors Alice starts at $z$ with 0. She answers each Bob move in a copy of $F$ within its own copy by Section 2. Each copy has an even number of blanks before every Bob turn. She pairs moves among the $2(k-1)$ added clique vertices, which always have an available color because their degree is $k-1$. The colored vertex $z$ is the only link between these regions. Thus Alice wins. Either added clique together with $z$ requires $k$ colors in any proper coloring. Consequently $\chi(G)=\chi_g(G)=k$.

With $\ell$ colors, if Alice does not open at $z$, Bob colors it next. At most one color can then be forbidden there. After Alice's next move, or immediately after an opening at $z$, Bob has a turn with $z$ colored and some copy untouched. Rename the color of $z$ as 0. Bob uses Sections 3 and 4 there. There are $2\lvert F\rvert+2(k-1)$ exterior blanks or two fewer. He can pair exterior moves exactly as before. This proves the theorem for unrestricted play. $`\square`$
