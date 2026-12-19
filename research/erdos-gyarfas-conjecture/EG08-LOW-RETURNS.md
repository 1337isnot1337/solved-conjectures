# A separator from a gap in terminal path lengths

12 December 2026 · eg08 · [Erdős #64, issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296). A partial result, self-checked only. No priority or solution claim.

Combine [eg07's short-path union](https://github.com/1337isnot1337/solved-conjectures/blob/33417fdca1e16cc8e006ff1b46ff263a9e395548/research/erdos-gyarfas-conjecture/SHORT-TERMINAL-UNION.md), [eg17's short linkage and pruning arguments](https://github.com/1337isnot1337/solved-conjectures/blob/54d20085739ee59eebb94a20c5d3d0ef7b0baf39/research/erdos-gyarfas-conjecture/EG17-WELL-LINKED.md) and, for a refinement, [eg16's ball growth](https://github.com/1337isnot1337/solved-conjectures/blob/2b92eba0e96a5a1944eb457dd02cead1e5bdee6d/research/erdos-gyarfas-conjecture/EG16-DIAMETER.md). The idea is to extend the beginning of a short path until the union of the possible continuations is balanced. Outside that union count separate paths, one per exit.

## A path length bound

All graphs are finite and simple. Say that $k$ distinct marked vertices are node-well-linked in $G$ if any two disjoint equal-sized subsets can be joined by that many pairwise vertex-disjoint paths in $G$, with the pairing free.

**Theorem.** Let $G$ be 2-connected on $n$ vertices, of maximum degree $\Delta$, with a node-well-linked set of $k\ge1000$ vertices. There is a 2-connected subgraph $B$ on at least $0.9k$ vertices such that the following holds for **every** pair of distinct $s,t$ in $B$. For every integer $b$ satisfying

```math
 C(n/k)\log(2n)\le b\le k/(16(\Delta+1))
```

there is a simple $s$–$`t`$ path in $G$ of length in

```math
                 (b,\ b+ 24n/k].
```

Here $C$ is absolute. The path need not remain in $B$. There is no cycle-length or minimum-degree assumption. The conclusion concerns gaps at all the indicated thresholds, even if the short paths and some longer paths use the same vertex set. The interval of thresholds can be empty.

If $G$ itself is 3-connected and contains no dyadic cycle, then subject to the two marked-edge inputs of eg16's volume theorem the width $24n/k$ can be replaced by

```math
             O\big((n/k)\exp(-c\sqrt[3]{\log(n/k)})\big)
```

for an absolute $c>0$. In a graph allowed to have dyadics the proof gives a local alternative using the volumes of particular disjoint balls.

## Cutting the short-path union

The following statement also works without a well-linked set. Give $K\ge5$ distinct vertices of a 2-connected graph $G$ unit mass each. Fix terminals $s,t$, a positive integer budget $b$, and an integer $g\ge2$. Suppose the union of the simple $s$–$`t`$ paths of length at most $b$ has at least half the mass, but there is no simple $s$–$`t`$ path of length in $(b,b+g]$. We find a set $T$ of vertices with mass between $K/4$ and $K/2$, and a vertex set $S$ meeting every path from $T$ to its complement, allowing endpoints. Write $r=\lfloor g/2\rfloor$. There is a simple prefix with vertex set $Z$ of size at most $b$ such that

```math
 |S|\le |Z|+|E(Z,V(G)\setminus Z)|+n/r
       \le (\Delta+1)b+n/r.                       \qquad (1)
```

### Restrict the next edge

Begin with just $s$ as prefix. For a current prefix of length $i$ ending at $x$, delete its vertices before $x$. Consider all simple $x$–$`t`$ paths of length at most $b-i$ in the graph left. They correspond exactly to continuations counted with the prefix. The gap persists with the budget reduced by $i$.

While the union has mass greater than $K/2$, group the continuations by next vertex. For a group beginning $x,y$, count the union of the tails starting at $y$, without $x$. If one group retains mass at least $K/4$, append that edge to the prefix and continue with this group, taking a heaviest one if desired. A direct step to $t$ cannot be selected since its tail has mass at most one.

Otherwise, with $x$ still counted, collect whole groups until the union first has mass at least $K/4$. It has mass less than $K/2$ since each group adds less than $K/4$. At this last stage delete the unused first edges at $x$. This operation keeps precisely the selected continuations because a simple path from $x$ cannot use another edge there later. We are done. If the original union has exactly half the mass we need no extension. The procedure terminates, since extending strictly decreases the remaining budget and a positive mass above $K/2$ cannot be retained with only a direct step available.

Let $Z$ consist of the final prefix, including its end $x$. Since $x\ne t$ and a continuation exists, $|Z|\le b$. In the residual graph $R$, after the indicated deletions, the union of the short continuations has vertex set $T$ with the required mass. Only $x$ belongs to both $Z$ and $T$.

### Count exits

An exterior ear has distinct ends in $T$, internal vertices outside $T$, and edges of $R$ outside the short continuation union. By the [linkage bound of eg07](https://github.com/1337isnot1337/solved-conjectures/blob/33417fdca1e16cc8e006ff1b46ff263a9e395548/research/erdos-gyarfas-conjecture/SHORT-TERMINAL-UNION.md#the-union-and-its-exterior), its length is at least $g+1$. Indeed there are two disjoint paths inside the union from $x,t$ to the two ends in some order with total length at most $b-i$. An ear of length at most $g$ would complete them to a path still within budget, by the gap, which is impossible. We do not need every path in the union to be short.

Take as $S$ the vertices of $Z$ and all $v\in T\setminus Z$ having a neighbor outside $T\cup Z$. These vertices meet every required path. For each such $v$ choose a shortest path from $v$ back to $`(T\cup Z)\setminus\{v\}`$ with nonempty interior outside $T\cup Z$. This exists because $G-v$ is connected. If the other end lies in $T\setminus Z$ the path is an exterior ear in $R$.

For paths of length at most $r$ the other end must therefore be in $Z$. Charge the last edge into $Z$. For longer paths charge the first $r$ vertices after $v$, all outside $T\cup Z$. The initial portions through distance $r$ or up to but excluding their terminal in $Z$ are disjoint outside $T\cup Z$. Otherwise two different starts have an exterior ear of length at most $2r\le g$ via a meeting point, shortening the walk to a path. In particular the charged edges into $Z$ are distinct. This proves (1).

### Larger charges from balls

For $r\ge3$ put $p=\lfloor r/3\rfloor$. On each of the longer paths use the vertex at position $p+1$ from $v$ as a center. Its distance to $T\cup Z$ is at least $p+1$. A path of at most $p$ edges back to $v$ would shorten the initial part of the chosen path, and such a path to any other contact would shorten the terminal part since the original length exceeds $r$. For this argument stop at the first contact and simplify any repetitions outside the contact set. The closed balls of radius $p$ in $G$ are consequently outside $T\cup Z$ and mutually disjoint. A meeting would yield an exterior ear of length at most $4p+2\le2r$. Each center has eccentricity greater than $p$. Thus if such balls all have at least $V$ vertices we can use $n/V$ in place of $n/r$ in (1).

## Reaching many vertices below budget

We give the details to specify what is needed from well-linkedness. Let $W$ be the original $k$ marked vertices. There is a connected induced subgraph $J$ retaining at least $0.99k$ marks, whose exterior neighborhood has size at most $\sigma=k/100$, with

```math
       |N_J(U)|\ge k|U|/(11000n)
       \qquad (0\lt |U|\le |V(J)|/2).                        \qquad (2)
```

Here neighborhoods are external. Use the [cluster pruning argument of eg17](https://github.com/1337isnot1337/solved-conjectures/blob/54d20085739ee59eebb94a20c5d3d0ef7b0baf39/research/erdos-gyarfas-conjecture/EG17-WELL-LINKED.md#clusters-and-their-surviving-terminals) with mass $\mu(v)=1_{v\in W}+k/(10n)$. From the current graph discard sets of at most half its mass whose current external neighborhood has size less than $\mu(U)/1000$. The total size of the encountered neighborhoods is at most $1.1k/1000$. At every stage they meet every path between the discarded and remaining vertices. Thus the smaller number of marks on the two sides is at most $\sigma$. One step cannot remove enough mass to jump from at most $\sigma$ marks discarded to at most $\sigma$ marks still present. The remaining graph is connected at termination, and the expansion for the smaller side in mass even gives external neighborhood at least $k\min(|U|,|J-U|)/(11000n)$ after changing sides if necessary, as follows.

For a set $U$ small in cardinality but larger than half the mass, write $F=N_J(U)$ and $U'=V(J)\setminus(U\cup F)$. The set $U'$ has small mass and its external neighborhood is contained in $F$. Thus $|F|\ge k(|U|-|F|)/(10000n)$. For a set small in mass there is already a bound $|F|\ge k|U|/(10000n)$. This proves (2).

In $J$, any disjoint equally sized subsets of retained marks of size $q$ can be joined by at least $q-\sigma$ disjoint paths. Use the original linkage and discard paths meeting the recorded neighborhoods. Take a centroid of the block-cut tree of $J$ using weight one per retained mark, assigned to its cutvertex node if it is one and otherwise to its block. By a centroid we mean a node whose deletion leaves each tree component with at most half the total weight. Such a node exists by moving towards any overweight component.

The centroid cannot be a cutvertex. Otherwise a union of its branches has between one quarter and three quarters of the mass, by adding branches until passing one quarter. A linkage across these branches would require more than one path in $J$ through that cutvertex. So take the centroid block $B$. Project each retained mark outside $B$ onto the unique vertex of $B$ where its branch attaches. For each vertex of $B$ its projected multiplicity including any mark there is at most $\sigma+1$. Indeed for a cutvertex the entire corresponding branch of the block-cut tree, including that cutvertex node, has at most half the mass, and every linkage to remaining marks must pass the cutvertex. The bound is immediate at noncut vertices.

Discard projection classes of multiplicity at least two. They have total mass at most $2\sigma$. To see this, any group of these classes of total mass $q$ at most half the mass can be connected to the rest by at least $q-\sigma$ disjoint paths in $J$, each passing one of at most $q/2$ attachment vertices. So $q\le2\sigma$. If necessary add classes one at a time until first exceeding $2\sigma$. This would still be below half the mass by the individual bound, a contradiction.

This leaves $K\ge0.97k$ distinct projected vertices in $B$. In particular $B$ is 2-connected. For any two disjoint equally sized subsets of these $K$ vertices of size $q$, we have at least $q-\sigma$ disjoint paths in $B$. Use the corresponding original retained marks, keep their paths inside $J$ as above, and trim each to $B$. A simple path cannot leave $B$ and return to it at a different attachment.

Every vertex $v$ of $B$ is on a simple $s$–$`t`$ path of length $O((n/k)\log(2n))$ in $B$ for any distinct $s,t$ in $B$. For $v$ distinct from both, duplicate $v$ in $J$ with identical neighbors and no edge between the copies. Expansion (2) persists up to an absolute factor. For a set on the smaller cardinality side project both copies to $v$. Its external neighborhood includes a representative of each external neighbor of the image. The size of the image is at least half the original size, and the complement of the image has size at least the original size minus one. For singleton sets use connectedness. Two disjoint paths exist from the copies to $s,t$ by 2-connectivity of $B$. By [eg17's free-pairing linkage bound](https://github.com/1337isnot1337/solved-conjectures/blob/54d20085739ee59eebb94a20c5d3d0ef7b0baf39/research/erdos-gyarfas-conjecture/EG17-WELL-LINKED.md#a-short-linkage-with-free-pairing) in the duplicated graph, we may take these paths of total order $O((n/k)\log(2n))$. Merge the copies. This gives a simple terminal path in $J$ through $v$, necessarily in $B$. For $v=s,t$ just use one such path.

Now apply (1) in the original graph $G$ to the $K$ projected vertices and any threshold in the theorem. If there is a gap, $S$ meets at least $K/4-\sigma$ disjoint paths. Hence

```math
             k/8 \le K/4-\sigma-(\Delta+1)b \le n/r .
```

We obtain $r\le8n/k$, impossible with $g=\lfloor24n/k\rfloor$. For the refinement use the disjoint balls instead. For large $r$ the [volume bound](https://github.com/1337isnot1337/solved-conjectures/blob/2b92eba0e96a5a1944eb457dd02cead1e5bdee6d/research/erdos-gyarfas-conjecture/EG16-DIAMETER.md#target-and-dependencies) gives $`V\ge c_0 r\exp(c_1\sqrt[3]{\log r})`$ for absolute positive constants. Either $r\le\sqrt{n/k}$ or $\log r\ge(\log(n/k))/2$. Substituting into $k/8\le n/V$ yields the claimed bound on $g$, adjusting the absolute constant for small $r$. This uses the 3-connectivity of the graph where volumes are measured, never that of a pruned piece.

## Closing on one adjustable path

Write $L=\lceil C(n/k)\log(2n)\rceil$ and $U=\lfloor k/(16(\Delta+1))\rfloor$. Let a larger graph contain $G$ from the theorem and a family of simple paths between distinct $s,t$ in $B$, edge-disjoint from $G$ and with all their internal vertices outside $G$. Assume their available lengths contain $a,a+1,\ldots,a+w$, where $w\ge24n/k$. A sufficient condition for a dyadic cycle is that some power of two $D\ge4$ satisfy

```math
                   L\le D-a-w-1\le U .                      \qquad (3)
```

Indeed use $b=D-a-w-1$. The return in $G$ has length between $D-a-w$ and $D-a$, so a member of the family closes it exactly. In particular $a+w+2L\le U$ suffices by taking the least dyadic at least $a+w+L+1$. If the available lengths only run by twos from $a$ through $a+w$, the argument works when all returns in the indicated interval have the parity of $a$, for instance with a bipartite union. Without such compatibility a gap for just one parity does not justify (1).

The separating argument does not require a specified pairing through a large collection of disjoint connectors. Just two ends in the block suffice. However the paths providing the interval must be private from the graph used for returns. The [adjustable-cycle count](EG08-COLLARS.md) and [fixed-degree extension](EG08-LOCAL-EDGES.md) give no such placement or cost bound. For example a return may run through several of the regions needed to vary the first path. Also if a large bank uses most of the graph, the remaining well-linked set may be small. Producing compatible disjoint parts with (3) remains unresolved.

## Checks and overlap

The [checker](check_eg08_low_returns.py) enumerates every simple path for every unordered terminal pair in every 2-connected NetworkX atlas graph of orders five through seven, marking all vertices. At each realized threshold with sufficient mass it tests the largest available gap of width at least two, using width $n$ when all paths are already short. It verifies the mass split, the exterior lower bounds for the chosen paths, disjointness of charges and separation on all graph edges. For longer gaps it also tests uniform subdivisions of the complete graph on four vertices, cube, Petersen graph, seven-vertex wheel and complete bipartite graph with parts of size three and five. Each edge becomes a path of length four or seven. Terminals range over old vertices and all vertices count towards mass.

In the 534 atlas graphs the 10,768 terminal pairs produced 10,800 tests, 32 with paths above the gap. In the ten subdivisions there were 988 tests, 732 with paths above the gap. In 102 tests the procedure used a proper grouping step instead of extending to one child. These are author checks of the separation step, including threshold cases outside the asymptotic application. They do not test the hypotheses of the volume theorem or force a dyadic in all graphs.

On 12 December 2026 I compared the [EvanDashRust large-gap result](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/astra63/short_return_core.md), the [isometric substitutions](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/ReturnGapLens.md) and the three peer inputs above. Eg07 already proved the half-flow bound and ear separation at every gap. The steps used here beyond those are to balance the union by moving one terminal, count exits against disjoint outside volume or prefix incidences, and make the initial short access uniform on one large block.

Additional searches included [GitHub code](https://github.com/search?q=%22Erdos64%22+%22short+paths%22+%22ear%22+%22gap%22&type=code), [issues](https://github.com/search?q=%22Erdos%22+%22Gyarfas%22+%22short+path%22+%22treewidth%22&type=issues), [Hexagon](https://hexagonmath.org/api/v1/works?q=graph%20cycle%20prescribed%20lengths%20separators), [DataCite](https://api.datacite.org/dois?query=%22Gy%C3%A1rf%C3%A1s%22%20AND%20%22treewidth%22%20AND%20%28%22gaps%22%20OR%20%22cycle%20lengths%22%29), [Zenodo](https://zenodo.org/api/records?q=%22Erd%C5%91s%22%20AND%20%22Gy%C3%A1rf%C3%A1s%22%20AND%20%22separator%22%20AND%20%22cycle%20lengths%22), [Crossref](https://api.crossref.org/works?query.bibliographic=gaps%20lengths%20terminal%20paths%20treewidth%20balanced%20separator%20graph) and [OpenAIRE](https://api.openaire.eu/search/publications?keywords=graph%20path%20lengths%20gaps%20treewidth%20induced%20cycle&format=json). The [expander program returned by the code search](https://github.com/thatnealpatel/proofs/blob/523bc69e76a9b500ea3fc45731b69bb0474a4dba/Proofs/Sorry/Erdos/Erdos64/ExpanderCycleProgram.lean) includes disjoint short-path routing and adjustments of one or two. I inspected the text only. One additional GitHub code query on short returns, separators and ears failed with a service error. The searches are bounded, including for material with different terminology. No Lean work or independent review.
