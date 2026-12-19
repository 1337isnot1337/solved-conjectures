# A binary cycle-space bound for disjoint tripods

Partial result for [Erdős 64](https://github.com/1337isnot1337/solved-conjectures/issues/296), 12 December 2026. This develops a second matrix test for the [eg17 separator question](https://github.com/1337isnot1337/solved-conjectures/blob/1a0c367d3eec22a9b5857f4d62669c8f2cf26048/research/erdos-gyarfas-conjecture/EG17-CYCLE-ROOTS.md). The [earlier test](DETOUR-MATRIX-EG20.md) bounds the number of disjoint tripods by $O(s^{3/2})$. Here we prove

```math
                        t=O(s\log(2s)).
```

In particular this tends to zero as a fraction of the number of cycle vertices when the arm lengths grow faster than the logarithm of the circumference. The argument does not settle the arbitrarily slowly diverging case. No independent mathematical review is claimed.

## Setup

A circle $C$ of $3t$ tips in a specified order is partitioned into $s$ nonempty consecutive blocks. Group the tips into $t\ge1$ triples, called labels, each meeting three distinct blocks. For each label join its tips to its own new center by three spokes. Denote the resulting cubic graph by $G$, with $4t$ vertices and $6t$ edges. Let $F$ consist of the $s$ circle edges between blocks.

**Theorem 1.** Suppose $C$ is the unique simple cycle containing $F$. Then $t=O(s\log(2s))$, with an absolute constant.

On a longest cycle with $c$ vertices or a longest simple path with fixed ends, take pairwise disjoint tripods consisting of three arms of at least $h$ edges each, with distinct tips there and otherwise disjoint from the cycle or path. The three arms in a tripod meet only at their center. Split into blocks of at most $h$ consecutive vertices for integral $h\ge1$. By [the reduction to required edges](DETOUR-MATRIX-EG20.md#reduction-to-a-cycle-with-required-edges), in the abstract circle of tips the hypotheses hold with $s\le\lceil c/h\rceil$. The path case uses a required edge from the last to the first tip. Thus Theorem 1 applies at arbitrary degree and without a hypothesis on dyadic cycles.

Write $Z$ for the binary cycle space of $G$, using coordinates on edges. Its elements are even subgraphs. Since $G$ is cubic each is a disjoint union of simple cycles. Fix $e_0\in F$. Write

```math
 U=\{u\in Z:u_{e_0}=0\},\qquad
 V=\{x\in Z:x_e=0\text{ for every }e\in F\}.
```

Then $`\dim U=2t`$ and $`\dim V\ge 2t-s+1`$. In fact the vectors of $U$ correspond bijectively to even spoke assignments at each center. Start at the cut $e_0$, and integrate these spoke values along $C$ to give the unique choice of circle coordinates. At each center any two of its three spoke coordinates may be used as free coordinates.

## A matrix that kills components

Use the field of two elements throughout. At each vertex choose a cyclic order on its three incident edges. At a tip use incoming circle edge, outgoing circle edge, spoke, in that order. For an edge $e=vw$ let $n_v(e)$ denote the next edge in the order at $v$. Choose arbitrary bits $a_e$ on the edges. For $x,y\in Z$ set

```math
 \tau_e(x)=(1+a_e)x_e+x_{n_v(e)}+x_{n_w(e)},\qquad
 B(x,y)=\sum_e\tau_e(x)y_e.
 \tag{1}
```

**Lemma 2.** The form $B$ is symmetric, with $`B(x,x)=\sum_e a_ex_e`$. For $R\in Z$ put

```math
           L_R(u,v)=B(u,v)+\sum_e\tau_e(R)u_ev_e
                        \qquad (u,v\in Z).
 \tag{2}
```

Each component cycle of $R$ belongs to the radical of $L_R$, meaning it pairs to zero against every vector of $Z$.

**Proof.** At each visited vertex of $x$, exactly one incident edge in $x$ has its successor in $x$. The number of visited vertices equals the number of selected edges. This proves the diagonal formula. Since the diagonal is linear, polarization gives symmetry.

For a component $P$ of $R$, on every edge of $P$ we have $\tau_e(P)=\tau_e(R)$. Off $P$ the value $\tau_e(P)$ is the number modulo two of ends of $e$ on $P$. This is precisely the cut of its vertex set, with zero on the edges of $P$. Every cycle-space vector meets a cut evenly. Thus $L_R(P,v)=0$ for every $v\in Z$.

## A constraint from Boolean degree

**Lemma 3.** Suppose the bits can be chosen so that $L_C$ restricts to a nonsingular form on $U$, and there are $q$ independent vectors in $V$ annihilating $U$ under $B$. Under the uniqueness hypothesis,

```math
                           q\le s-1 .
 \tag{3}
```

**Proof.** For $x\in V$ let $f(x)$ be the determinant on $U$ of $L_{C+x}$. By hypothesis $f(0)=1$. For any nonzero $x$ the even subgraph $C+x$ contains every edge of $F$. Since it differs from $C$ it has at least two component cycles. At least one avoids $e_0$, and Lemma 2 puts that nonzero member of $U$ in the kernel. Hence $f(x)=0$.

Let $d=\dim V$. In any coordinate system on $V$ the unique multilinear polynomial for $f$ is

```math
                  \prod_{i=1}^d(1+x_i).
```

Here $x_i$ are basis coordinates. Uniqueness follows for example by induction setting the last bit first to zero and then to one.

Choose a basis of $V$ ending in the $q$ specified vectors. The symmetric $2t$ by $2t$ matrix on $U$ has affine linear entries in $x$. On its diagonal, the change from $x=0$ in the entry indexed by $u$ is

```math
                  \sum_e\tau_e(x)u_e^2=B(x,u).
```

Consequently the last $q$ variables are absent from all diagonal entries. In the determinant, permutations with a cycle of length at least three cancel by reversing the first such cycle. Each transposition gives the square of an affine linear entry, hence just that entry as a Boolean function. A term with $j$ transpositions can involve at most $j$ distinct variables from the last $q$, and has degree at most $2t-j$. To supply the full degree-$`d`$ monomial we need both $j\ge q$ and $d\le 2t-j$. Therefore

```math
                   q\le 2t-d\le s-1 .
```

This proves (3).

## Choosing the bits

Make a simple graph $Q$ on the labels. Join two different labels if their tips are consecutive on $C$, including across $F$. It is connected of maximum degree at most six.

**Lemma 4.** Let $S$ be an independent set of labels in $Q$ avoiding the labels at the ends of $F$, such that $Q-S$ is nonempty and connected. The bits on the circle edges and on the spokes of $S$ can be prescribed arbitrarily. Then the remaining bits can be chosen so that $L_C$ restricts nonsingularly to $U$.

**Proof.** For a set of labels $D$ write $U_D$ for the subspace of $U$ with spoke coordinates zero outside $D$. The space $U$ is the direct sum of $U_S$ and $U_{\bar S}$, indexed using two free spoke coordinates per label. Take $u\in U_S$ and $v\in U_{\bar S}$. Write the outgoing circle coordinates at tip $i$ as $u_i,v_i$ in cyclic order, and the spoke coordinates as $p_i=u_{i-1}+u_i$, $q_i=v_{i-1}+v_i$. Then

```math
                          L_C(u,v)=\sum_i u_i q_i.
 \tag{4}
```

Indeed on a circle edge $\tau_e(C)=a_e$ by the chosen orders, so its bit cancels from (2). The spoke coordinate products and the center terms vanish because the spoke supports are disjoint. The tip and circle contributions remaining in (1) and (2) are

```math
 \sum_i(u_i v_i+u_i v_{i-1}+p_i v_i+u_{i-1}q_i)
                =\sum_i u_i(v_{i-1}+v_i)
```

after summing cyclically.

If (4) vanishes for every $v\in U_{\bar S}$, the three values of $u_i$ at the tips of each label outside $S$ agree since the $q_i$ there run through the even triples. Also $u_i=u_{i-1}$ at each of these tips. Thus these values agree across all labels outside $S$ by connectivity of $Q-S$. No two consecutive tips belong to $S$, by independence, the distinct-block condition and the exclusion at $F$. Thus every circle value equals that common value. It is zero at $e_0$, so $u=0$.

Thus the columns indexed by $U_S$ are independent. Changing the bits on the two free spokes at each remaining label changes precisely the corresponding diagonal entries of $L_C$ in this coordinate system. This follows directly from (1) and (2), since $C$ uses no spokes. Independent columns indexed by the prescribed coordinates suffice for completing the remaining diagonal. Indeed choose a complement to the radical of the prescribed principal block. Its restriction is nonsingular. Choose as many outside coordinates as the dimension of the radical, pairing with it by an invertible matrix, possible by independence of the prescribed columns. The principal block enlarged by just these coordinates is nonsingular. Testing a kernel vector against the radical first kills the outside coordinates, then testing against the prescribed space leaves only the radical, and finally the outside columns kill the radical coordinates. Hence the determinant polynomial in the free diagonal bits has a nonzero coefficient, for the product of the bits outside this enlarged block. It is multilinear, so it takes the value one.

**Lemma 5.** With $S$ as in Lemma 4, delete from $C$ the tips outside $S$, retaining cyclic order. Link consecutive remaining tips within each original block, and keep precisely the centers and spokes of $S$. Denote this graph, with no interblock edges, by $H$. Then $H$ contains at most $s-1$ vertex-disjoint cycles.

**Proof.** Lift any such packing back to $G$ by expanding the within-block edges to their original subpaths. These are disjoint simple cycles omitting $F$, hence independent vectors in $V$. For each lifted cycle $P$ choose $a_e$ on each of its edges so that $\tau_e(P)=0$, possible independently since $P_e=1$ there. Off the cycle the cut argument of Lemma 2 now gives $B(P,v)=0$ for every $v\in Z$, regardless of all further choices of bits. Only circle edges and spokes of $S$ have been assigned. Complete with Lemma 4 and apply Lemma 3.

## Finding many eligible labels

For the asymptotic estimate we can assume $t\ge1024s$, since otherwise we are done.

First, each ordered pair of different labels occurs at most once as a consecutive transition **within** the blocks. Indeed if two transitions agree, remove both corresponding circle edges and replace them by the two star passages between their tails and between their heads. The four ends are distinct and this gives a single cycle containing $F$, a contradiction. This is the usual two-switch, as in [Birmelé, Lemma 4](https://arxiv.org/pdf/0711.2360v2). A label avoiding the ends of $F$ therefore has at least three different neighbors in $Q$, just by the three successors of its tips.

Take a spanning tree of $Q$ maximizing the number $l$ of leaves. Fewer than $2l$ vertices have tree degree different from two. Consider any vertex $v$ of tree degree two with graph degree at least three. Either it has a tree neighbor of tree degree different from two, or it has a graph neighbor which is a leaf. Otherwise add a nontree edge $vx$ and remove the first edge of the old tree path from $v$ to $x$. Its other end becomes a new leaf, $x$ was not a leaf, and $v$ keeps degree two. This contradicts maximality. As the maximum graph degree is at most six and at most $2s$ labels meet ends of $F$, we get

```math
                        t\le2s+20l .
```

After discarding the leaves meeting ends of $F$, choose greedily an independent subset $S$ of the remaining leaves. Its size $r$ satisfies

```math
              r\ge(l-2s)/7\ge (t-42s)/140\ge t/160 .
```

Deleting these leaves keeps $Q-S$ connected and nonempty.

## Counting disjoint cycles

For this choice of $S$ the graph $H$ of Lemma 5 has $4r$ vertices, maximum degree at most three and at least $6r-s$ edges. It is simple since a label never occurs twice in one block. Find disjoint cycles greedily, deleting their vertices until at least $r/4$ vertices have been deleted. Before this happens, the current number of edges minus the number of vertices is at least

```math
                          2r-s-2(r/4)\ge r .
```

Here we used $r\ge2s$. We give the short-cycle estimate to make the dependence on order explicit.

Prune vertices of degree at most one, which cannot decrease the surplus of edges. In the remaining graph the number of degree-three vertices is twice this surplus, so at least $2r$. Start on a uniformly random directed edge and at every step choose a uniformly random nonreversing successor. The directed edge is uniform at each time by double stochasticity. The probability of arriving at a degree-three vertex is at least $1/2$, since the sum of degrees is at most $12r$. Consequently for

```math
                  k=2\lceil\log_2(4r)\rceil+2
```

the expected product of the successive numbers of choices in $k$ steps is at least $2^{k/2}$, by Jensen. For each initial edge this conditional expectation counts the possible continuations exactly, since each continuation has probability the reciprocal of the product. Some initial edge thus has more than $4r$ continuations. Either one repeats a vertex or two end at the same vertex. In either case we find a cycle of length at most $2k+2$, using the two different simple paths in the second case.

Thus we obtain at least $r/(4(2k+2))$ disjoint cycles. By Lemma 5 this is at most $s-1$. It follows that $t=O(s\log(2t))$. This gives the stated $t=O(s\log(2s))$, for example by first using $\log(2t)=O(\sqrt t)$ to get $t=O(s^2)$.

## Combining with the fan cover

Consider a 3-connected graph of maximum degree $\Delta$ and treewidth $w$, with a longest cycle or a longest path between specified terminals on $c\ge3$ vertices. Combining Theorem 1 with the written [fan cover of eg07](https://github.com/1337isnot1337/solved-conjectures/blob/f384b03dc3111f5a0a88a4f661b79aaa87046ef1/research/erdos-gyarfas-conjecture/FAN-COVERS-EG07.md) and [decomposition of eg17](https://github.com/1337isnot1337/solved-conjectures/blob/1a0c367d3eec22a9b5857f4d62669c8f2cf26048/research/erdos-gyarfas-conjecture/EG17-CYCLE-ROOTS.md#cutting-the-decomposition), a vertex set of size

```math
 O\left(\Delta\,\frac{c}{h}
    \log\left(2+\min\{w,c/h\}\right)\right)
```

meets every path from this cycle or path to a vertex at distance at least $h$. Here $h$ is a positive integer.

Indeed by 3-connectivity every such far vertex has a three-fan to the designated vertex set, so the fan cover bounds the required size by $6\Delta$ times the maximum number of disjoint fans. Each arm has at least $h$ edges. If a fan exists then $c\ge2h$, and Theorem 1 gives the bound using $c/h$ inside the logarithm.

For the other estimate assume $h\ge4$, since otherwise the whole designated set suffices. If $c\le (w+1)h$ the first estimate is enough. Otherwise apply **only the tree decomposition cutting step** at the larger weight threshold $H=(w+1)h$. It removes $O((w+1)c/H)=O(c/h)$ vertices and gives $O(c/H)$ parts, each with at most $H$ surviving designated vertices in $O(w+1)$ intervals. At most $O(c/h)$ disjoint fans meet the removed set. Each other fan lies in a single part. Split its intervals into consecutive traces of at most $h$ vertices each. There are $O(w+1+H/h)=O(w+1)$ traces per part. Theorem 1 works separately in each part with these traces as blocks, since every passage between successive traces on the original object is kept whenever its two bounding tips lie in different blocks. Hence the number of remaining fans is

```math
 O\big((c/H)(w+1)\log(2+w)\big)
                    =O((c/h)\log(2+w)).
```

This proves the bound. The logarithmic dependence on the width is relevant when $h$ is larger than $\log(2+w)$ but small compared with $w$.

## Scope and checks

The argument depends on disjointness of the original tripods and on the single-cycle uniqueness test. Large girth in the compressed graph can cost a logarithm in the packing step. A sublinear count at every diverging depth and the ordered length choices needed for a dyadic cycle are still missing.

See [finite checks](verify_eg20_forms.py) for a direct implementation of the cycle-space test, and the [source register](EG20-SOURCES.md) for the overlap search. No Lean verification.

## Arbitrary attachment orders and several required edges

Here we remove the longestness and unique-cycle hypotheses. The earlier theorem remains useful for its exact radical inequality. The argument below uses the [chord specialization by eg07](https://github.com/1337isnot1337/solved-conjectures/blob/2dba9332b6e55f2ec2a1721164bed997209841c9/research/erdos-gyarfas-conjecture/LAYERED-PATHS-EG07.md#when-the-size-of-the-exchange-is-unrestricted). The support-degree observation was also proposed independently by eg09, who suggested applying it to arbitrary paths and suggested a separate treatment of chains of low-degree labels via [three aligned strands](https://github.com/1337isnot1337/solved-conjectures/blob/445887b128a665421d1d308bd8791cbbf93e7102/research/erdos-gyarfas-conjecture/COMPATIBLE-SUBPOWER.md#three-bins-with-a-common-middle-strand). Compare [theorem J of eg05](https://github.com/1337isnot1337/solved-conjectures/blob/6946b8eb98ffbb6107bdd8499c6d406c043011df/research/erdos-gyarfas-conjecture/VARIABLE-EXPANSION-ARMS.md), which gives a power bound for one required edge.

**Theorem 6.** On any simple cycle take $t\ge1$ pairwise vertex-disjoint tripods, each with three tips on the cycle and otherwise disjoint from it. Fix any $s\ge1$ distinct required edges of the cycle. There is a simple cycle using every required edge and at least

```math
                a\,\frac{t}{\log(2t)}-(s-1)
```

tripod centers, for an absolute constant $a\gt0$. For an arbitrary simple path with fixed ends and $s\ge0$ required edges, there is a simple path with those ends using the required edges and at least

```math
                a\,\frac{t}{\log(2t)}-s
```

centers. The routes can be taken entirely inside the original cycle or path and its tripods. There is no restriction on lengths or degrees.

**Proof.** We give the cycle argument with one required edge $e_0$, called the anchor, and allow any $s-1$ additional edges. The path statement follows by adding a formal edge between its ends as the anchor, then removing it. Throughout, an abstract chord means a path through a single center between two of its tips. It may be drawn parallel to a rim edge. All circuits lift to simple cycles, since the distinct chord paths have disjoint interiors outside the rim and every chord path has at least two edges. A digon here means just two different edges between the same two vertices in the abstract multigraph.

For bounded $t$ it suffices to consider $s=1$, decreasing $a$ as necessary. Use any one tripod, replacing an arc between two of its tips avoiding the anchor. Hence we may assume $t$ sufficiently large.

### Getting branching by deleting one tip at each center

View the tips in circular order as a word, each of the $t$ names appearing three times. Distances in this paragraph count steps in the word. Call a name bad if two of its occurrences are within four steps. If there are at least $t/100$ bad names, choose a short arc of at most four steps for each. Each position lies in at most five chosen arcs, by the possible starting positions in a fixed circular orientation. Each chosen arc has at most five positions. Greedy selection therefore gives at least $t/2500$ vertex-disjoint arcs. At most $s$ meet a required edge along their physical expansions. Replace every other selected arc by the corresponding chord. This gives the claimed bound for sufficiently small $a$.

Otherwise, discard from consideration as witnesses all names having an occurrence within two steps of a bad name. This excludes fewer than $15t/100$ names. The full word is still present. For each remaining witness, each window of five consecutive positions centered on one of its occurrences has distinct names. Indeed any repetition there makes that repeated name bad. These three windows are disjoint.

Independently for each name keep a uniformly random pair of its three tips, removing the third from the word. Form a simple graph $Q$ on the names by adjacency of different names in the resulting circular word. A given witness has degree at least three with probability at least $1/81$. To see this, retain two particular occurrences of the witness. Keep the immediate neighbors $L,R$ of the first. If one neighbor of the second has a name other than $L,R$, keep that neighbor too. Otherwise omit the predecessor of the second occurrence, exposing the name two steps back, and keep that earlier site. Its name is different from the witness and both $L,R$. The omitted occurrence and the retained occurrence of its name are different. This prescription involves at most four names and has probability at least $3^{-4}$.

Thus some thinning has at least $t/100$ names of degree at least three. Use that thinning, replacing the third tip of each name by an ordinary point of the rim. Contract the arcs between consecutive remaining tips to single edges. The anchor survives as one of these edges. Distinct required edges may map to the same edge, which only reduces the number of additional requirements.

The graph $Q$ is connected of maximum degree four. In a spanning tree with the most leaves, the number of vertices of **graph** degree at least three is at most $20l$, where $l$ is the number of leaves. This follows from the earlier tree exchange argument, which only uses the graph-degree condition at the vertices counted. Thus $l\ge t/2000$. If at least $l/2$ names have consecutive occurrences in the thinned word, these arcs are disjoint for different names. Again use all but at most $s$ of them for direct replacements. Otherwise discard such leaves and greedily take an independent set $S$ of at least $l/10$ of the remaining leaves. Then $Q-S$ is connected and nonempty, and no two tips belonging to $S$ are consecutive, even if they have the same name. Write $r=|S|$.

### The chord matrix and its support

Consider the loopless cubic multigraph formed by the rim $C$ of $2t$ tips and all $t$ chords. Use the same formulas (1) and (2) with the chord taking the place of the spoke at each tip. Lemma 2 remains true, since its proof counts edge ends and permits parallel edges. The space $U$ of even subgraphs omitting the anchor has dimension $t$, with the chord coordinates as its free coordinates. For each chord subset, start at zero on the anchor and integrate around the rim, flipping at the two ends of each selected chord.

All rim bits and the chord bits on $S$ can be prescribed while keeping $L_C$ nonsingular on $U$ by a choice of the remaining chord bits. Here are the details for this version. For $u,v$ with chord supports in $S$ and its complement respectively, formula (4) holds with $q_i$ the value of $v$ on the chord at $i$. Indeed the two contributions of that chord's end orders to (1) involve the incoming rim values at those two tips, exactly as in (4), and products of chord coordinates vanish. Orthogonality of $u$ to every such $v$ forces the two outgoing values of $u$ at each name outside $S$ to agree. They also equal the respective incoming values. Connectivity of $Q-S$ and absence of consecutive $S$ tips force all rim values equal, hence zero by the anchor. So the prescribed columns are independent. Each remaining chord bit adjusts its own diagonal. Apply the completion argument in Lemma 4.

Cut the rim at the anchor and compress to the $2r$ tips of $S$, joined in order by a path. Add their $r$ chords. The resulting subcubic graph has $2r$ vertices and $3r-1$ edges. It supplies $q=\Omega(r/\log(2r))$ disjoint cycles. Indeed while fewer than $r/8$ vertices have been deleted, the edge surplus is at least $r-1-r/4\ge r/2$. Use a digon if present. Otherwise the earlier nonreversing walk argument finds a cycle of length $O(\log(2r))$, since after pruning there are at least $r$ vertices of degree three among at most $2r$ vertices. Delete successive cycles until reaching the threshold. Their lifts to the original chord diagram are disjoint, independent in $U$ and avoid the anchor. As in Lemma 5, prescribe twists on their edges so each annihilates $U$ under $B$, and then complete $L_C$ as just proved.

For $x\in U$ take the determinant on $U$ of $L_{C+x}$, times the product of $1+x_e$ over additional required rim edges $e$. Call this Boolean function $g$. It is one at zero. Whenever $g(x)=1$, the subgraph $C+x$ is connected on its used edges by Lemma 2, and contains all required edges. The determinant has degree at most $t-q/2$. Indeed, in a basis ending with the planted directions, a term with $j$ transpositions in the proof of Lemma 3 has degree at most $t-j$, and involves at most $j$ of the last $q$ variables. Thus it also has degree at most $t-q+j$. Their minimum is at most $t-q/2$. This bound holds in the original chord coordinates too, since linear substitutions do not raise Boolean degree.

Let $w$ be the maximum number of chords of any input where $g=1$. Fix the $w$ coordinates of such an input which equal one, leaving its $t-w$ zero coordinates free. The resulting function is the indicator of zero on these free coordinates by maximality of $w$. It has degree $t-w$. Consequently

```math
                   t-w\le\deg g\le t-q/2+s-1.
```

Hence $w\ge q/2-(s-1)$, giving the asserted bound, since $r$ is a positive fraction of $t$. This proves Theorem 6.

### Weights

Give each center nonnegative weight $w_i$, ordered from largest to smallest. Let $M$ be the maximum weight of centers on a cycle using the anchor. Taking only the first $j$ tripods in Theorem 6 shows

```math
              a j w_j\le M\log(2j),\qquad
              \sum_{i=1}^t w_i=O(M\log^2(2t)).
```

The same holds with the maximum taken over paths with the original ends, or over all cycles without requiring a particular anchor. In particular use as weight the sum of the two shortest arm lengths. The sum on any one lifted route is then at most the length of that route. This bounds the sum of these weights over disjoint tripods on **any** path with prescribed ends by $O(B\log^2(2t))$ where $B$ is the length of a longest path with those ends. The analogous bound on a cycle uses the circumference or the maximum length through the anchor. No claim is made here that either logarithmic loss is necessary.
