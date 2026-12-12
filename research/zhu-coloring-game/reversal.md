# Arbitrarily long losing intervals in the vertex coloring game

**Theorem.** Let $k,L$ be integers with $26\le k\lt L$. There is a finite connected simple graph $G$ with
```math
\chi(G)=\chi_g(G)=k
```
on which Bob wins with **every** palette size $\ell$ satisfying $k\lt\ell\le L$.

Here $\chi_g$ is the least number of colors with which Alice wins. The board starts empty. Alice moves first. On a turn the player chooses any blank vertex and gives it any color absent from its colored neighbors. Completion wins for Alice. A blank vertex with no available color wins for Bob. There are no passes, lists or prescribed moves in the theorem.

This answers both [Zhu's Question 1 on p. 255](https://www.sciencedirect.com/science/article/pii/S0095895698918780/pdf#page=11) and [the companion question on p. 256](https://www.sciencedirect.com/science/article/pii/S0095895698918780/pdf#page=12) negatively. It also answers [Hollom's Questions 1.1 and 1.2](https://doi.org/10.1016/j.dam.2024.01.007). Already $L=k+1$ gives a failure of monotonicity. For a fixed $k\ge 26$ no other single number of colors works for all graphs of game chromatic number $k$. Fewer colors cannot suffice by definition, and any proposed larger number can be taken as $L$. In particular there is no uniform threshold above which Alice always wins. The graph depends on $L$.

The proof first constructs a position right after one possible opening. Two kinds of vertices can reserve a color for opposite sides of the construction. In the critical case Alice has just enough of them to deal with all $k-3$ remaining colors. With a larger palette Bob can leave a color unreserved. A binary tree lets him remove the other unwanted colors without letting Alice spoil the copy he will use.

## 1. A board after one opening

Set $m=k-3$ and $h=L-1$. We describe a graph $F$ with Bob to move. Color 0 is initially forbidden exactly on a specified independent set $W$. Think of an already colored vertex outside $F$, adjacent just to $W$. No other initial restriction is imposed.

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

If Bob plays in an unsafe core and it acquires a second distinct one of the three colors, both must be on the same side. The opposite side has a blank, as otherwise the core is safe. Alice puts the third color there immediately. This makes the core safe. While at most two of the three colors occur, no blank in the core can be blocked. Each Bob move can require this reply in at most one core.

If $b$ is already colored this suffices. All noncore vertices have permanent choices by facts 1 and 3. On a free turn Alice can play there, in a safe core, or in any other core using a protected color. In the last case she represents the opposite side if one side is already represented and the opposite side is incomplete. If neither side is represented she can start either side. Thus her free move preserves the condition.

We will also use the argument with $b$ still blank, early enough that fresh colors are available. If at most two unsafe cores initially have a representative of the fixed colors, Alice can color $b$ on her first free turn, within three replies. Each compulsory reply makes one of those cores safe, and the Bob move requiring that reply cannot at the same time start another core. A move by Bob at $b$ himself suffices too.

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

A fresh color here means one not previously used, counting the initial 0 as used. The following short opening will take at most twelve rounds of one Bob move and one Alice move before $b$ has a color and a defense is established. Even including 0 this uses at most 25 colors. Throughout these rounds an unused color is legal everywhere, so in particular there is no early block.

**If Bob first uses 0 on $U$**, Alice plays a fresh $p$ on a second vertex of $U$. If Bob takes the last vertex there, Alice gives $b$ a fresh color. This gives Section 2.2 if Bob repeated 0 or $p$, and Section 2.1 otherwise. If Bob plays anywhere else, Alice takes the last vertex of $U$ with a fresh color. Now the three protected colors meet the condition of Section 2.1, with at most one move in any core.

**If Bob first uses a nonzero color on $U$**, Alice puts a fresh color on another vertex of $U$. There are three protected colors counting 0, and no core has been touched. Use Section 2.1.

**If Bob starts outside $U$**, Alice puts a fresh $p$ on $U$. After Bob's second move at least one vertex of $U$ remains blank. Ordinarily Alice gives it a fresh $q$, and uses Section 2.1 with $0,p,q$. There have been at most two core moves. The only way two distinct colors from this triple could already occur in the same part is if Bob used 0 in a core and then $p$ on the same side. Indeed $p$ was fresh after his first move and $q$ would be fresh after his second. If 0 and $p$ occur in opposite parts of a core, that core is safe.

**The exception.** Bob has played 0 and $p$ in the same part of one core. Two vertices of $U$ are blank. On her second turn Alice puts a fresh color in the opposite part. She wants to put that color on $U$ next, thereby protecting the opposite part.

If the opposite part is still incomplete and Bob plays that color on $W$, Alice uses a new fresh color on another vertex of the opposite part. She repeats this rule until the opposite part is complete or Bob does something else. The delaying moves by Bob are all in $W$ and hence neither take a vertex of $U$ nor play in a core.

- If Bob does something else while the opposite part remains incomplete, Alice can put her most recent fresh color on $U$. At least one of the two blanks there remains, and no vertex of $W$ has that color. Use 0, $p$ and this color in Section 2.1. Both parts of the core are protected.
- If Alice completes the opposite part, the core is safe already. After the next Bob move she puts a fresh color on a remaining vertex of $U$ and uses this color with 0 and $p$.

In either case at most one move could have touched any other core. Alice needs at most seven moves in the opposite part, beginning with her second move. Thus she reaches Section 2.1 by her ninth move. In every invocation of that section at most two unsafe cores initially have any of the three representatives, so at most three further replies are needed for $b$. This proves the promised bound and finishes the smaller game.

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

In its cores the available colors are exactly those missing from $B$ and $b$. Keep 0, the possible protected color $p$, and $v$. On successive turns Bob removes each other available color by playing it at the current internal vertex, starting at the root of the tree. There are at most $\ell-1\le h$ colors to remove, since 0 is kept. Fill unused steps with the color at $b$. Each intended removal is legal because the color is absent from $U$ and the descendant cores are untouched. The filler color is legal by fact 3.

After each such move Alice can touch at most one child subtree. Bob goes to an untouched child. Previously colored internal vertices are not adjacent to the new internal vertex. At depth $h$ Bob has an untouched leaf with the desired core lists. All controls and all internal vertices meeting its cores are now colored. No exterior move can affect any list in the leaf, and conversely no move in it affects a blank outside.

At this Bob turn the outside blank count is even, since $F$ and the leaf both have even size. Bob answers every exterior move of Alice by an exterior move. Another exterior blank exists by parity, and either a legal move exists there or Bob has already won. Only finitely many such pairs can occur. It remains to win on the leaf.

## 4. The leaf attack

All four satellites admit $v$, and none admits 0 or the possible $p$. Each can also use the color of $b$, which is absent from the core. Any other satellite choice besides $v$ is equally harmless to the core.

Bob puts $v$ on the satellite seeing $X$. If there is no $p$, the core lists were just $`\{0,v\}`$. Now all of $X$ must take 0 and all of $Y$ must take $v$. After Alice's reply Bob can put $v$ on the satellite of an untouched pair in $Y$. No completion is then possible.

Suppose there is a $p$. This is the three-pair attack from the [earlier bipartite list construction](https://github.com/1337isnot1337/solved-conjectures/blob/af9c80442050108fde85ea1dd690002cde93acb0/research/zhu-coloring-game/groups.md). Now $X$ has only $0,p$, while $Y$ still has $0,p,v$.

If Alice immediately plays 0 or $p$ in a part, Bob gives another vertex of that part the other color. Doing this on $Y$ blocks $X$. Doing it on $X$ forces every vertex of $Y$ to take $v$. Alice cannot touch every pair and its satellite on her next move. Bob plays $v$ on the satellite of an untouched pair, blocking it.

Otherwise a delay means playing a satellite or using $v$ on $Y$. Bob answers Alice's first delay with $v$ on the satellite of an untouched pair. Those two vertices of $Y$ have to stay blank throughout the delays, since neither can use $v$.

To see that Bob can keep answering delays, count one unit for each untouched pair together with its satellite, and one for the extra vertex of $Y$. Initially there are four units. The first delay in a pair leaves either zero or two individual delays there.

- If the satellite takes $v$, none remains.
- If the satellite takes anything else, both vertices can take $v$.
- If a vertex of the pair takes $v$, the other can take $v$ and the satellite can take the color of $b$.

The individual delays do not interfere. Each delay changes parity, so Bob receives an odd positive number of units after every Alice delay. He can answer until Alice must use 0 or $p$ in the core. He plays the other color in the same part. The three vertices of $X$ and the two reserved vertices of $Y$ supply the needed second blank and a vertex to block on the opposite side. This proves the larger-game win on $F$.

## 5. Removing the prescribed opening

Take three disjoint copies of $F$ and a new vertex $z$ adjacent to the three sets $W$ and to no other vertices of these copies. Add two disjoint cliques of order $k-1$, each completely joined to $z$ and with no other edges to the rest. This is $G$. It is connected, and has $90k\cdot 2^h+2k-7$ vertices. The argument uses the [earlier opening reduction](https://github.com/1337isnot1337/solved-conjectures/blob/af9c80442050108fde85ea1dd690002cde93acb0/research/zhu-coloring-game/README.md#one-prescribed-vertex).

With $k$ colors Alice starts at $z$ with 0. She answers each Bob move in a copy of $F$ within its own copy by Section 2. Each copy has an even number of blanks before every Bob turn. She pairs moves among the $2(k-1)$ added clique vertices, which always have an available color because their degree is $k-1$. The colored vertex $z$ is the only link between these regions. Thus Alice wins. Either added clique together with $z$ requires $k$ colors in any proper coloring. Consequently $\chi(G)=\chi_g(G)=k$.

With $\ell$ colors, if Alice does not open at $z$, Bob colors it next. At most one color can then be forbidden there. After Alice's next move, or immediately after an opening at $z$, Bob has a turn with $z$ colored and some copy untouched. Rename the color of $z$ as 0. Bob uses Sections 3 and 4 there. There are $2\lvert F\rvert+2(k-1)$ exterior blanks or two fewer. He can pair exterior moves exactly as before. This proves the theorem for unrestricted play. $`\square`$
