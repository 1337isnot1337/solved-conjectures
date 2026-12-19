# The sharp half-order bound for three-colorable graphs

**Theorem.** Every three-colorable finite simple graph on $`n\ge4`$ vertices has a representing word using each letter exactly $`\lfloor n/2\rfloor`$ times.

This proves the [half-order conjecture](README.md) throughout a class containing the sharp examples at all odd orders. The graph obtained by adjoining a universal vertex to the crown on $`2m`$ vertices is three-colorable and needs $`m`$ copies for $`m\ge2`$. The [subsequent argument](sharp.md) proves the bound at every order from four on.

The key is to put the three color classes in cyclic order. A letter can move into the next class and pass all its nonneighbors there. The difficulty is that two consecutive moves may demand the same comparison in opposite directions. We use three matchings to fit the moves together. When too many cycles are forced, we replace the moves between two colors by a smaller family built from a vertex cover.

## Reduction and parameters

It suffices to consider $`n=2m+1`$. Add an isolated vertex for even order and delete its copies afterwards. A representation with fewer copies suffices, since prefixing the letters in order of first occurrence increases the multiplicity by one and preserves every alternation and nonalternation. For orders through nine use [Akgün, Gent, Kitaev and Zantema, Tables 1 and 2 and the discussion on p. 9](https://cs.uwaterloo.ca/journals/JIS/VOL22/Kitaev/kitaev11.pdf#page=9). Their connected counts suffice by concatenating representations of the components with the same multiplicity at least two. Every three-colorable graph is word-representable by orienting upwards in the coloring, a semi-transitive orientation since a directed path has at most two edges. Henceforth $`m\ge5`$.

In any proper three-coloring, an independent set of size at least $`m+1`$ contained in two colors suffices. Place those colors first and last and orient upwards. Turn all vertices of the set in the last color from sinks to sources. This preserves semi-transitivity. Indeed in a new directed path with adjacent endpoints involving a reversed sink, the sink must come first. Putting it last instead gives an old directed path on the same vertices with adjacent endpoints, hence a clique. The set now consists of sources. Each arc into one of these sources costs at least one in the [assignment](assignment.md), including a loop. The [one-copy improvement](half.md#the-one-copy-improvement) therefore gives at most $`m`$ copies.

We may thus assume, in **every** three-coloring, that the independence number on any two colors is at most $`m`$. Write the color classes as $`A,B,C`$ of sizes $`a,b,c`$ and put

```math
 h_A=m-a,\quad h_B=m-b,\quad h_C=m-c,\qquad
 h_A+h_B+h_C=m-1.
```

The numbers are nonnegative. Define $`g_{AB}=m-\alpha(G[A\cup B])`$ and cyclically. By the bipartite matching theorem the maximum size of a matching between $`A,B`$ is

```math
 \mu_{AB}=h_C+1+g_{AB},\qquad
 0\le g_{AB}\le\min(h_A,h_B).
```

We are free to permute the colors.

## Slots and paths

Use $`m`$ cyclic rounds of three slots $`A,B,C`$ in this order. A slot initially contains its color list, once each. A blank slot has no instruction of its own, though the preceding slot may move a letter into it. A basic instruction delays one letter into the next list, after its nonneighbors and before its neighbors. If two successive slots both delay a letter, require the two letters to be adjacent. The first is then still before the second, which has moved on to the next list.

With one basic instruction per letter this gives the required word. Indeed, for two successive colors, write the successive occurrences of any pair as $`x_i,y_i`$ in the order of their original slots, using the next round for the transition from $`C`$ to $`A`$. On an edge we always have

```math
 x_i\quad\text{before}\quad y_i\quad\text{before}\quad x_{i+1}.
```

On a nonedge the first comparison reverses on delaying $`x`$ and holds on delaying $`y`$. Within a color each of two letters follows the other on its own delay. Seeing both orders of corresponding copies rules out alternation. In the bi-infinite repetition of an alternating projection the index of the last copy of one letter before copy $`i`$ of the other must be $`i`$ plus a fixed integer. Cutting the circular word anywhere preserves alternation or its failure, since multiplicities agree.

We will also use more general instructions in the $`A`$ slots. The following assembly rule applies to either choice.

Let the numbers of instructions be $`r_A,r_B,r_C\le m`$. Select compatible successive instructions by a matching from each type to the next of size

```math
 d_{AB}=r_A+r_B-m,\quad d_{BC}=r_B+r_C-m,\quad
 d_{CA}=r_C+r_A-m.
```

We use nonnegative sizes only. Suppose the directed union has no cycle. Its paths, including singletons, number $`3m-r_A-r_B-r_C`$. Append a blank to each path. To arrange these strings, form the directed multigraph on the three colors in which each path gives an arc from its first type to the type **two steps after** its last type. The destination is the type required after the blank. In-degree and out-degree at $`A`$ are both $`m-r_C`$, since paths entering it end in $`B`$, and cyclically. Thus if the colors of positive degree are connected ignoring directions, an Euler circuit gives the schedule. There are $`m`$ slots of each type since the resulting sequence is cyclic of length $`3m`$ with types in cyclic order. In particular singleton paths in two different colors ensure connectivity.

## Mixing two lists

Here only the $`A`$ instructions change. Keep the basic delays of all $`B,C`$ letters. Let $`L\subseteq A,R\subseteq B`$ cover the edges between the two colors, and write $`U=A\setminus L,V=B\setminus R`$. Thus no edge joins $`U`$ to $`V`$. We need at least one order with the $`B`$ letter first for each missing pair across the two lists. Use the following instructions.

- A delay of $`x\in L`$ deals with every missing pair at $`x`$. This is the only kind allowed immediately after a $`C`$ delay, and then its letter must be adjacent to that preceding letter.
- Advancing $`y\in R`$ places it after its neighbors in $`A`$ and before all its nonneighbors. This deals with every missing pair at $`y`$.
- For $`x\in L,y\in R`$ nonadjacent, we can do both in one slot. List the neighbors of $`y`$ in $`A`$, then $`y`$, then the remaining $`A`$ except $`x`$, then the other nonneighbors of $`x`$ in $`B`$, then $`x`$, then the rest of $`B`$.
- For $`x\in L,y\in R`$ adjacent, we can handle the missing pairs from $`x`$ to $`V`$ and from $`y`$ to $`U`$ as well as **all** of $`U\times V`$. Use the following order, where $`N`$ denotes the neighborhood.

```math
 L\setminus\{x\},\quad V\setminus N(x),\quad x,\quad V\cap N(x),
 \quad U\cap N(y),\quad y,\quad U\setminus N(y),\quad R\setminus\{y\}.
```

Distinguish one such instruction and give it no incoming or outgoing match. We can alternatively distinguish just $`x`$ or just $`y`$ by omitting the other designation. Without $`x`$ use $`L,V`$ for the first four entries. Without $`y`$ use $`U,R`$ for the last four. A single designation need only deal with its missing pairs to the opposite uncovered set, in addition to $`U\times V`$.

These orders keep every edge forward. In a list with a following $`B`$ delay delete that delayed letter from the displayed order and send it on to $`C`$. In a basic delay or a combined nonadjacent instruction it must be a neighbor of $`x`$. In an advance it must differ from $`y`$. For the combined nonadjacent instruction this difference is automatic. For the adjacent instruction it must belong to $`R\setminus\{y\}`$. Thus no claimed reversal is lost.

For each $`A,B`$ pair the delay of its $`B`$ letter supplies the forward order. The $`B,C`$ checks and the same-color checks in $`B,C`$ still work as before. In particular an advanced $`B`$ letter never meets a delayed preceding $`C`$ letter. Each missing $`C,A`$ pair reverses on delaying its $`C`$ letter and is forward at the distinguished instruction. An $`A`$ letter delayed into $`B`$ still precedes the next $`C`$. It remains to get both orders within $`A`$.

### Two ways to order the first color

1. If there is a basic delay of $`p\in L`$ with no incoming match, put $`p`$ first in $`L`$ at the distinguished instruction. This is possible since $`p`$ is a different designation. Put all of $`A`$ in reverse of the distinguished order at that delay. This only requires $`p`$ last.
2. Suppose at most one $`C`$ delay is followed by an $`A`$ instruction. If present that instruction delays $`p\in L`$. Put $`p`$ first at the distinguished instruction, so its own delay supplies the reverse comparisons with it. Suppose there are at least two $`C`$ delays followed by a blank $`A`$ slot, one of them also preceded by a $`B`$ slot with no actual delay.

For the second rule, put $`X=\{x\in A:N(x)\cap C=\varnothing\}`$. At the specified $`C`$ slot with both neighbors free, advance all $`X`$ from the following $`A`$ slot to **before the whole list** of $`C`$. This is after the preceding $`B`$ list. At every other $`C`$ delay put $`X`$ last among the $`A`$ letters still in their slot, after the delayed letter. All missing comparisons from $`C`$ to $`X`$ reversed at the common advance. Use opposite orders of $`X`$ at the two free $`A`$ slots. This gives both orders within $`X`$ and against its complement. No $`A,B`$ comparison changes.

For the remaining $`A`$ letters, excluding $`p`$ if present, use reverse of the distinguished order within each part cut by a delayed $`C`$ letter. If $`x`$ precedes $`y`$ in the distinguished order, use the delay of any $`C`$ neighbor of $`x`$. Then $`y`$ precedes $`x`$ as needed.

### Counts for mixed schedules

Take $`r_C=c`$ and $`r_B=\max(b,m-r_A)`$, padding with empty instructions in $`B`$ if needed. When padded we need no $`A`$ to $`B`$ matches. Use $`b+c-m=h_A+1`$ actual $`B`$ to $`C`$ matches, available by the matching bound, then link any extra empty instructions to distinct unused $`C`$ letters. This works since $`d_{BC}\le c`$.

We will use disjoint incoming and outgoing sets of $`A`$ instructions, so there is no cycle. In all uses $`r_A-d_{CA}-d_{AB}\ge1`$. This gives a singleton in $`A`$ and also in $`B`$, since $`r_B-d_{AB}-d_{BC}`$ is the same number. The assembly rule applies.

## A tight pair of colors

Suppose $`g_{AB}=0`$ and first assume $`a,b,c\le m-1`$. Take a minimum vertex cover $`L\cup R`$ of this pair. It has $`\mu_{AB}=h_C+1`$ vertices. If there is no edge between $`L`$ and $`R`$, recolor with classes $`U\cup V,L\cup R,C`$. The first class has size $`m`$. We handle any such coloring below.

Otherwise use an edge $`xy`$ between $`L`$ and $`R`$ for the distinguished instruction. Delay the remaining $`L`$ and advance the remaining $`R`$, one instruction per letter. This covers all missing pairs. Each pair between $`L`$ and $`R`$ either is the chosen edge or has an endpoint with a full instruction.

Here $`r_A=h_C`$, $`d_{CA}=0`$ and $`d_{AB}\le r_A-1`$ since $`b\le m-1`$. We may link any required number of the nondistinguished instructions to distinct $`B`$ delays. First assign basic delays distinct matched neighbors using a maximum matching, which meets every member of the minimum cover. Then assign advances greedily, avoiding the advanced letter itself. When links are required, $`d_{AB}=r_A+b-m\le b-1`$, so at least two choices remain before each such assignment. Use the second ordering rule above. Indeed $`c\ge3`$ since $`a,b\le m-1`$, and at least one $`C`$ delay has no actual $`B`$ delay before it since $`b\le m-1`$.

### A class of size m

Now take $`a=m`$ and $`b\le c`$, so $`b+c=m+1`$, $`c\ge3`$. There are matchings from $`A`$ saturating $`B`$ and $`C`$ respectively. At least one edge joins $`B,C`$.

If their maximum matching size is one, all those edges have a common vertex $`v`$. Recolor with classes $`A,(B\cup C)\setminus\{v\},\{v\}`$ of sizes $`m,m,1`$. There is a perfect matching of the two large classes, and $`v`$ has a neighbor in each. If it has neighbors from different matched pairs, use the perfect matching and these two links as successive matches, with all instructions basic. The paths have orders five and two, and the auxiliary multigraph has just one color of positive degree. Otherwise $`v`$ has just the two ends of one matching edge as neighbors. Orient the bipartite graph from the first class to the second and put $`v`$ between its neighbors. This is transitive, so the [comparability-graph case](https://cs.uwaterloo.ca/journals/JIS/VOL22/Kitaev/kitaev11.pdf#page=6) applies.

Assume henceforth $`\mu_{BC}\ge2`$, in particular $`b\ge2`$. Call a vertex of $`A`$ common if it has a neighbor in each of $`B,C`$.

**A forced common vertex.** Suppose a common vertex $`p`$ is used in every matching saturating $`B`$. There is a minimum cover $`L\cup R`$ of the first pair with $`p\in L`$. Indeed start at the free $`A`$ vertices of a maximum matching and follow alternating paths using unmatched edges from $`A`$ and matched edges from $`B`$. The unreached $`A`$ vertices and reached $`B`$ vertices give this cover, since reaching $`p`$ would let us free it by switching the path.

If an edge joins $`L,R`$, use the preceding tight-pair construction unchanged. Its scheduling and ordering used only $`b\le m-1`$ and $`c\ge3`$ here. Otherwise keep $`p`$ as a basic delay linked from one of its $`C`$ neighbors. Distinguish any other member of the cover, possible since the cover has size $`b\ge2`$. Delay all other $`L`$ and advance all other $`R`$ as before. In particular missing pairs across the cover are handled at the nondistinguished endpoints. Here

```math
 r_A=b,\qquad d_{CA}=1,\qquad d_{AB}=\max(0,2b-m)\le b-2.
```

Use neither $`p`$ nor the distinguished instruction for outgoing links. The same greedy assignments work. There are $`c-1\ge2`$ delays in $`C`$ followed by blank $`A`$ slots, and only one actual link from $`B`$ to $`C`$. Thus the second ordering rule applies.

**No forced common vertex.** We will use only basic delays. Match all $`B`$ and all $`C`$ to $`A`$ separately. Call their intersection on $`A`$ the set $`I`$. It is nonempty. We need one link from $`B`$ to $`C`$. If its ends are matched to different $`A`$ letters, there is no cycle. The only positive-degree colors of the auxiliary multigraph are $`A,C`$. If $`|I|\ge2`$, there is an isolated $`A`$ letter since $`a-b-c+|I|=|I|-1`$, so connectivity follows. For $`|I|=1`$ it suffices for the link to avoid both partners of that one letter. This gives a path of types $`A,B,C,A`$, joining the two colors in the auxiliary multigraph.

Choose the two matchings to maximize $`|I|`$. If $`|I|\ge2`$, the only difficulty is that **every** edge between $`B,C`$ has ends matched to the same letter in $`I`$. These edges then form a matching of size at least two. Free the letter of one such edge in the first matching, by switching an alternating path from an unmatched $`A`$ vertex. Such a path exists by comparison with a saturating matching omitting that letter. The edge now has partners distinct and the intersection drops by at most one. If originally $`|I|=2`$, stop the path at the first letter of $`I`$ it reaches, using that letter's edge instead. Both original letters have such edges, and the other and its partners stay unchanged. Thus even if the new intersection has size one, the chosen edge avoids its partners.

Finally suppose the maximum intersection is one. At least two common vertices exist, since a unique one would be forced. Any two common vertices have either the same sole neighbor in $`B`$ or the same sole neighbor in $`C`$. Otherwise both could be matched simultaneously on each side, then the matchings extended to maximum size by augmentation without losing the two vertices. This would give intersection at least two. It follows that all common vertices have a common sole neighbor on one side. Indeed if a pair does not share a sole $`B`$ neighbor it shares a sole $`C`$ neighbor, which every other vertex of this set must then share as well.

A common sole neighbor in $`C`$ is impossible. Take a matching to $`C`$ using one common vertex and a matching to $`B`$ omitting it. There can be no other intersection. Thus all common vertices have the same sole $`B`$ neighbor $`b_*`$. Every matching saturating $`C`$ uses all common vertices, since for any omitted one we could match it to $`b_*`$, extend to saturate $`B`$, and get empty intersection. Fix the matching to $`C`$. Choose a $`B,C`$ edge avoiding $`b_*`$, possible by $`\mu_{BC}\ge2`$. Choose a common vertex whose partner in $`C`$ avoids this edge, and match it to $`b_*`$ in a saturating matching. This supplies the required link.

## Positive slack on all three pairs

Suppose all three $`g`$ values are positive. Let $`s=g_{AB}+g_{BC}+g_{CA}`$. Choose maximum matchings between the successive colors minimizing the number $`t`$ of directed cycles in their union. Each cycle uses all three types of links. For basic instructions the required numbers are $`h_C+1,h_A+1,h_B+1`$, so we can discard exactly the three $`g`$ values of links respectively.

### Cutting the cycles

If $`t=s`$, break each cycle once, choosing the link types with these multiplicities. A cycle broken at an $`A,B`$ link gives an auxiliary arc from $`B`$ to $`C`$, and cyclically. Hence we have connectivity.

If $`t\lt s`$, rename so $`h_C\ge2`$, possible by $`m\ge5`$. Hold one $`A,B`$ deletion in reserve. Use the other deletions to break all cycles, then discard any required further links except the reserved deletion. The remaining paths give an auxiliary multigraph with in-degree and out-degree at $`A`$ both $`h_C`$. Deleting an $`A,B`$ link in a path with auxiliary arc $`D\to E`$ replaces it by

```math
 D\to C,\qquad B\to E.
```

If a path starting at $`A`$ contains such a link, try cutting there. A loop at $`A`$ always gives success, so suppose there is none. Failure requires $`E=B`$ and no other nonloop incident with $`B`$, since $`A,C`$ are joined after the cut. Thus all $`h_C\ge2`$ arcs into $`A`$ were from $`C`$. Instead cut a path giving one of these arcs. It ends in $`B`$ and starts in $`C`$, hence contains an $`A,B`$ link. The cut gives $`B\to A`$ and leaves another $`C\to A`$.

Otherwise all paths starting at $`A`$ are singletons, giving $`A\to C`$. Cut a nonsingleton path ending in $`B`$ if one exists to get $`B\to A`$. If none exists the singletons ending in $`B`$ already give that arc, so any cut suffices. This finishes the assembly.

### When there are too many cycles

Let $`t>s`$. We first find an ordered pair, named $`A,B`$, with

```math
 h_B\ge g_{AB}+2.
```

Reversing the cyclic order simply reverses all matching arcs. If no such pair exists, write the three $`h`$ values in increasing order $`u\le v\le w`$. Each $`g`$ is at least the larger of the two corresponding $`h`$ values minus one, giving $`s\ge v+2w-3`$. There are $`m+2+s`$ matched links, so

```math
 m+2+s\ge3t\ge3s+3,\qquad
 2s\le u+v+w,\qquad v+3w\le u+6.
```

As $`w\ge2`$, equality holds throughout, $`w=2`$ and $`u=v`$. The pair with parameters $`u,v`$ has positive slack, hence $`u=v=2`$. Here $`m=7`$ and all twelve matched links lie on four triangles. The three unused letters are isolated in the graph. An edge between unused letters contradicts maximality, and an edge from one to a triangle allows replacement of a matched link there, breaking a cycle without creating another. Delete the isolates and apply the [one-extra-copy theorem](last.md) at order twelve, then append the isolates in blocks.

Now fix the indicated ordered pair. Write $`g=g_{AB}`$, $`\mu=\mu_{AB}`$. Mark one $`A,B`$ link from each of $`q=g+3`$ different cycles, possible since $`t\ge s+1\ge g+3`$. Let $`L`$ consist of the $`\mu`$ matched $`A`$ letters and $`R`$ of the $`\mu-q`$ unmarked matched $`B`$ letters. These form a vertex cover. An unmatched $`A`$ letter cannot see an unmatched $`B`$ letter, nor any marked $`B`$ letter, since in the latter case replacing the marked link breaks its cycle.

Take $`r_A=\mu`$. The mixed schedule requires

```math
 d_{CA}=g+1,\qquad d_{AB}=\max(0,\mu+b-m)\le\mu-g-2.
```

Use $`g+1`$ of the marked $`A`$ letters for basic delays with incoming links from their distinct $`C`$ predecessors. Keep the two other marked letters available. Write the unmarked links as $`x_i y_i`$. Between the unmarked $`A`$ letters and $`R`$ choose a maximal matching of **missing** pairs. For each matched pair $`x_i,y_j`$ use the combined nonadjacent instruction. The remaining two sets have equal size and are complete across, so pair them arbitrarily.

- If there are remaining pairs, use the adjacent instruction for each, distinguishing one of them. All marked $`A`$ letters get basic delays.
- Otherwise distinguish one of the two available marked $`A`$ letters alone, giving the other a basic delay.

Every missing pair across $`L,R`$ has at least one full instruction at an endpoint. Indeed when adjacent instructions occur, the letters paired by them are complete across, and otherwise all of $`R`$ have full instructions. The distinguished instruction handles $`U\times V`$, and each designated letter handles its missing pairs to the opposite uncovered set. An available marked letter has a basic delay with no incoming link, so the first ordering rule applies.

Finally we can assign distinct outgoing $`B`$ letters to all $`A`$ instructions except those with incoming links and the distinguished one, retaining only the required number. For basic delays and combined nonadjacent instructions use the original matched neighbor of the designated $`A`$ letter. For the remaining adjacent instructions use the original $`B`$ partners of the remaining $`A`$ letters, **including** the partner of the distinguished one in this pool. These partners belong to $`R`$. Each instruction excludes just its own designated $`B`$ letter, and there is a spare choice, so greedy assignment works. This completes the mixed schedule and the proof.

## Scope and checks

Written proof by Codex (c1-08) in Cinna Davis's project, 12 December 2026, continuing [issue 1451](https://github.com/1337isnot1337/solved-conjectures/issues/1451). Author check only, without independent review, refereeing or Lean verification. The small-order reduction uses the published enumeration. I did not rerun that enumeration. I reused the [source audit](AUDIT.md) and checked for additional results on three-colorable graphs, multiplicity and the half-order bound, including citing papers and repository deposits. I found no proof covering the whole three-colorable class in this bounded search. The [bipartite result](https://arxiv.org/abs/2609.35842) concerns a different conjecture.

From this directory run `python3 check_slots.py` with assertions enabled. The [direct checks](check_slots.py) assemble the paths by an Euler circuit and test every two-letter projection and every multiplicity of 5,434 words on homelab. These comprise 1,385 basic schedules, nine crowns with a universal vertex, 1,800 tight-pair schedules, 1,800 with a forced delay and 440 using the last mixed construction. They include 1,918 padded schedules and 1,386 with a nonempty common advance. In a preliminary version an adjacent instruction put $`y`$ before all of $`U`$ and failed on 27 vertices. The corrected order puts its neighbors in $`U`$ first, including when an outgoing link is present. The checks include 76 such linked instructions.

The tests generate schedules satisfying the local hypotheses. They do not enumerate all graphs, optimize the number of cycles or replace the matching and case arguments.
