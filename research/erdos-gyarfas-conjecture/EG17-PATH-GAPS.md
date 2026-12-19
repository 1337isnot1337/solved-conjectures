# A square-root bound for the gap below a longest cycle

12 December 2026, eg17. Partial written results for [Erdős 64](https://www.erdosproblems.com/64), [issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296). These arguments concern simple undirected paths and cycles, with lengths measured in edges. No independent review or resolution claim.

## Statements

Let $P$ have length $L$. Consider cycles, paths between fixed distinct vertices, or cycles containing one fixed edge, always in a finite simple graph. Let $1\le g\le L$ be integral and suppose that no object of the same kind has length in $`(L-g,L)`$. We can take the gap to the next shorter length, or take $g=L$ if there is no shorter one.

**1.** In a 2-connected graph of maximum degree $`\Delta`$ with $r$ vertices of degree two, if $P$ is **longest** among the specified objects, then

```math
                      g=O(\sqrt{\Delta L}+r).
```

In particular this requires no exclusion of cycle lengths in a graph of minimum degree three.

**2.** For **any** $P$, including at an internal gap, in a connected graph of diameter $D$ and maximum degree $`\Delta`$,

```math
                      g=O(\sqrt{\Delta DL}).
```

Here we do not require a degree lower bound. The proof only needs short paths from sites of $P$ to distant sites in its order.

**3.** Assume a smallest nonempty graph of minimum degree at least two, at most two vertices of degree two and no dyadic cycle exists. In such a graph every **longest** $P$ as above satisfies

```math
                      g=O(\sqrt{L\log(2L)}).
```

In this assertion a dyadic cycle has length a power of two at least four. The minimum is over this auxiliary class, including two-defect graphs. It cannot be inferred that a least counterexample to the original conjecture has this minimality property.

Only the second assertion deals with gaps below an arbitrary length. A bound on one gap at the top alone does not yield dense returns near the previous power of two. In particular these results do not establish even one dyadic length.

## Bins and two exchanges

Treat the fixed-edge cycle case as a path by cutting at that edge, which must be restored in every candidate. In this case each candidate path has to avoid the cut edge. For the unmarked cycle take any linear start, keeping the closing edge intact in the exchanges. Take the list in order, so reversing the orientation as a whole is always permitted. We work with the resulting linear list of sites of $P$, numbering $L$ or $L+1$. The unused closing or cut edge is never a connection. A connection between two sites is a chord or a path using only vertices outside $P$ in its nonempty interior. Its object is that chord or the component off $P$ containing the interior. A foot of a component is a site adjacent to it. Any two different feet of the same component can be joined by such a connection.

We may assume $g\ge100$. Use $`k=\lceil 10(L+1)/g\rceil`$ consecutive bins as equal as possible. Each has at least $g/20$ and at most $g/8$ sites. All comparisons below involve fewer than $g$ deleted edges of the original object. A strictly positive saving is therefore impossible. If $P$ is longest, every successful exchange must have saving exactly zero.

Take connections with pairwise disjoint interiors and distinct feet. Suppose two connections between bins $I,J$ occur in the same order in each bin. Delete the arc in each bin between their feet and insert the connections. This keeps a single path or cycle. If their costs are $q_i,q_j$, set

```math
 \delta_{ij}=q_i+q_j-d_{ij},
 \qquad d_{ij}=\text{sum of the two within-bin distances}.
```

The change in length is $`\delta_{ij}`$.

Now take four different bins in the order $I,U,J,V$, with two connections between $I,J$ in reversed orders, and two between $U,V$ in reversed orders. Delete the interval between the two feet in each bin and insert all four connections. The result is again one path or cycle. Indeed close a path temporarily, and read the names of the connections at the eight feet in order,

```math
                         a,b,c,d,b,a,d,c.
```

The retained portions link $b,c$ then $d,b$ then $a,d$ then $c,a$, a single cycle on the four names. The change is the sum of the two corresponding deltas. This is an instance of the connected-exchange test in [eg20's note](https://github.com/1337isnot1337/solved-conjectures/blob/8d6fcc317ba87e8021dcc66e7e7588b3faaea94a/research/erdos-gyarfas-conjecture/DETOUR-MATRIX-EG20.md).

## The crossing obstruction at a maximum

Assume $P$ is longest. Every component off $P$ has at most two feet in any three consecutive bins. Indeed every connection between two feet there must have length exactly their separation, by substitution. Three feet attached as leaves of a tree in the component with its incident edges have strict triangle inequalities for their three distances. This contradicts equality with the three distances on the list. Chords are also impossible within any three consecutive bins, since they would have to join consecutive sites and the graph is simple.

For two bins draw a diagonal of the polygon on the bins if they are nonadjacent in the polygon and there are **ten** connections between them with different objects and pairwise distinct feet. Call these pairs rich. There is no restriction on the costs of connections.

**Claim.** Rich diagonals do not cross. If they did, retain five connections on the first, and then five on the other avoiding the first five objects. Consider either five. No three can be in the same order on the two bins. Otherwise the first exchange gives zero delta on all three pairs, whereas in monotone order

```math
                 \delta_{12}+\delta_{23}-\delta_{13}=2q_2>0 .
```

This uses additivity of the two distances in the middle, also valid for reversed order. Thus there are three in reversed order, by the elementary monotone subsequence bound. To see this, record the lengths of the longest increasing and decreasing subsequences ending at each entry of the second-bin order read along the first. Those pairs of lengths are distinct, and five do not fit into two by two.

For the two reversed triples, every choice of two from each gives a connected exchange of the second kind. The two deltas must sum to zero on **every** choice. Hence each triple has constant delta. The displayed identity then makes both constants strictly positive, a contradiction.

A family of noncrossing polygon diagonals misses an interior bin $I$, meaning a bin other than the first and last in linear order. Indeed choose a diagonal with least linear span. Any bin strictly inside that span cannot have a diagonal to the outside by noncrossing, or to either end or the interior by minimality. With no diagonals any interior bin works.

## Proof of the first assertion

In a 2-connected graph a component off $P$ has at least two feet. We use the following elementary fact. Suppose a connected nonempty interior with just two feet has all its vertices of degree at least three, counting edges to the feet. Assume every component left by deleting one internal vertex can reach a foot. The passages through the interior between the two feet cannot all have the same length.

For a proof take a smallest contrary interior. Choose one passage. It has no shortcut chord incident to an interior vertex. Some internal vertex therefore sees a component left off the passage. That component has at least two contacts on the passage by the deletion condition. Every through route between two contacts must equal their separation on the passage. As above, three contacts violate strict triangle inequalities. With two contacts we have a smaller contrary interior, since a part stranded on deleting one of its vertices would also be stranded in the original. This proves the fact. The deletion condition is automatic for the components under consideration by 2-connectivity. The same proof, with the two feet as terminals and ignoring a possible direct edge, shows existence of a shorter fixed-end path at minimum degree three whenever one starts with a longest one. For cycles take the two ends of one cycle edge and exclude the edge itself.

In the missed bin $I$ disregard sites of degree two and sites seeing components containing degree-two vertices. This costs at most $3r$ sites since each such component has at most two feet there. Every remaining site has a connection to a bin outside the three consisting of $I$ and its two neighbors. Indeed at a site away from the ends of the list take an unused incident edge. For a chord this follows from local substitution. For a component it follows from the bound of two feet locally and the unequal-passage fact.

For each remote bin $J$, choose a maximal family of connections between $I,J$ with distinct feet and different objects. There are at most nine. Every other connection meets one of these objects or uses one of their feet. There are at most $18$ sites of $I$ incident to the chosen objects. At most nine more are selected feet in $I$. At each selected foot in $J$ there are at most $`\Delta`$ incident objects, each covering at most two sites of $I$. This bounds the number of sites accounted for by $J$ by $`O(\Delta)`$. Consequently $`g=O(r+\Delta k)`$, proving assertion 1.

## Proof at any gap with a diameter bound

Here lengthening $P$ is allowed. The following argument only needs that, from each site more than $2D$ places from its own bin ends, some path of length at most $D$ reaches a site outside that bin. This holds in the diameter setting. A path can be stopped before using the cut or closing edge, since either it has already reached an outside site or its use would be between the two end bins. We use this condition only in interior bins.

Assume $g\ge1000D$. For a connection of length at most $3D$ whose feet both lie in one bin, the distance along the bin is at most its length, by the forbidden shortening. More generally this holds for feet in three consecutive bins. Take in each interior bin sites spaced $7D$ apart after removing those within $4D$ of either end. There are at least $`c g/D`$ selected sites per bin, for some absolute $c>0$. From each, follow a path of length at most $D$ until first reaching an outside site of $P$. Here “outside” refers to the bin. Up to the last contact with the bin, the path can have moved by at most $D$ places in the order. Indeed every portion between successive contacts pays at least its span, by the previous observation. Its final portion is a connection, with first foot within $D$ of the selected start. The other foot is outside even the two neighboring bins, since otherwise the last portion pays at least its span, which exceeds $D$.

The first feet are more than $4D$ apart. Connections from one bin have disjoint interiors. A common interior vertex would join two first feet by a route of cost at most $2D$ off the list, impossible. At most $`\Delta`$ connections can have the same last foot since their entering edges are distinct.

Draw a diagonal for any pair supplied with four such connections **from one bin** to the other, with distinct last feet. The order must reverse on the other bin. Otherwise the first exchange gives a shortening, since the first feet alone are more than $4D$ apart. If two diagonals cross, choose two connections of one pair. Each can meet the interiors of at most one connection of the second pair. Indeed otherwise the two first feet of the latter could be joined off the list at cost at most $3D$. There are no coincident feet across the two pairs. Thus two further connections of the second pair can be used disjointly. The second exchange saves a positive amount less than $g$, impossible.

Take the missed interior bin as before. It supplies at most $`3\Delta`$ connections to each target bin. Hence $`g/D=O(\Delta k)`$, proving assertion 2. This argument has no ambient width, girth or connectivity requirement beyond the stated access condition.

For instance let a fixed simple graph $R$ of diameter $D$ contain an $s,t$ path shorter than $a$ and one longer than $b$, and no such path with length in $[a,b]$. Here $1\le a\le b$ are integers. With $L$ the least length above $b$, we have $`L-a=O(\sqrt{\Delta DL})`$, so

```math
                    b-a=O(\sqrt{\Delta D a}+\Delta D).
```

If an exterior adjustable path can close **every** such return independently with every integral cost from $p$ through $q$, an avoided power $M$ with $a=M-q$, $b=M-p$ therefore bounds $q-p$ by the same expression whenever the straddling paths exist. For a step-two menu an analogous application requires the compatible parity for the returns, as in a bipartite $R$ with the correct endpoint colors.

## Removing the degree parameter at the two-defect minimum

Take a least graph in assertion 3. It is connected by minimality and 2-connected as well. If it had a cut vertex, take that vertex together with a component of its deletion containing at most one bivalent. At most two sites have degree below three in the resulting graph. Repeatedly discard vertices of degree below two. This leaves a nonempty graph, since the component together with its attachment contains a cycle by counting degrees, and each discarded vertex accounts for the at most one new deficient site. This contradicts minimality. We will use the same pruning argument whenever a smaller subgraph or comparison graph contains a vertex of degree at least three and has at most two sites below degree three. A finite tree with a vertex of degree at least three has at least three leaves.

Use the missed bin $I$ from the maximum case. Let $A$ be the three consecutive bins centered there. As before ignore sites of $I$ of degree two or touching an object containing a bivalent off the list. For each bin outside $A$ select the same maximal family of at most nine connections. Disregard all feet in $I$ of all selected objects and put the selected remote feet in a set $H$. We have disregarded $O(k)$ sites and $`|H|=O(k)`$.

Every remaining site in $I$ admits a chord or an incident component reaching outside $A$. For **any** such object incident to such a site, every foot outside $A$ belongs to $H$. Otherwise the connection to that foot would enlarge the selected family for its bin. Choose one object for each remaining site. A chosen chord is already an edge to $H$.

### Components with few external contacts

For a chosen component $W$, keep its interior and its edges to the feet. It has at most two feet in $A$. Identify all its feet in $H$ to one site $z$. A double incidence to $z$ gives a two-edge path between distinct members of $H$ through $W$. The dyadic test uses a subgraph chosen according to the number of near feet.

* If there is a single near foot (in $A$), include it.
* If there are two near feet, omit **both** for this test.

Such a cycle must visit $z$, and must open there to a path between two different members of $H$, since the original graph is dyadic-free. Discard the component upon either such success and record one resulting path. The interior of a recorded path lies in $W$, with the possible exception of the single near foot, which in this case is the site that chose this component. Thus all these interiors are disjoint and miss $H$. A link has length at most $2L$, since each of its one or two portions between successive list contacts is at most $L$ by longestness.

Use the [EvanDashRust disjoint link count](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/ManyHubLinkPacking.md). For any fixed power-of-two length $d\ge2$, the graph on $H$ with a link for each such path has no parallel edges because two would close a cycle of length $2d$. It has no dyadic cycle because one would lift to a simple cycle with length multiplied by $d$. By [Liu and Montgomery, Corollary 1.3](https://arxiv.org/pdf/2010.15802v2#page=3) it has $`O(|H|)`$ edges. The sequence condition holds from a sufficiently large fixed power onward. We therefore discard $`O(k\log(2L))`$ components, each covering at most two positions in $I$.

An undiscarded component must have two near feet. With only one the graph in the test has every internal vertex of degree at least three and only two possible exceptions, contradicting minimality after pruning. In the two-foot case write $a,b$ for the near feet. In the graph including $a,b,z$ every nonempty subset $U$ of $W$ has at least three neighbors outside itself. Otherwise take $U$ with its at most two neighbors and all edges incident to $U$. If $z$ does not occur this is a smaller subgraph of the original graph. If $z$ occurs, neither $a$ nor $b$ can occur with it, since a proper subset of $W$ has a neighbor in $W$ and $W$ itself has all three neighbors. This graph therefore passed the dyadic test. Either case contradicts minimality after pruning.

### The needed short links

We prove a variant of [eg09's two-bin analysis](https://github.com/1337isnot1337/solved-conjectures/blob/746bbf68774c338666991299e37494767a6aac5d/research/erdos-gyarfas-conjecture/CIRCUMFERENCE-GAPS.md). We allow a square through $z$ and a near foot, as the cycle test just used does not cover these.

Suppose a connected interior $W$ with external neighbors $a,b,z$ satisfies the three-neighbor property just proved, and all $a,b$ passages through $W$ have one length of at least three. Suppose there is no square in $W$ with $a,b$ adjoined or in $W$ with $z$ adjoined. Only edges incident with $W$ are used. Then every $a,b$ passage has length three, and both its internal sites are adjacent to $z$.

Indeed, choose a passage $Q$. In the application a passage of length two would have span two by local substitution, yielding a physical square with the intervening list site. The span condition holds for every passage because both near feet are in $A$. There is no chord with an end internal to $Q$. Any component $U$ of $W$ off $Q$ has at most two contacts on $Q$ since all routes between contacts through $U$ have length equal to their separation. By the three-neighbor property it has exactly two and also sees $z$. The contacts are at least three apart since a two-step substitute for a two-edge segment makes a square avoiding $z$. Apply induction on the order of the interior to $U$ with these two contacts and $z$. Both square conditions and the three-neighbor condition are inherited.

Thus such a component has contacts at positions $i,i+3$, and its replacing passage has both internal sites adjacent to $z$. Different such contact intervals cannot cross strictly. If their ends are $p<q<r<s$ paired $p,r$ and $q,s$, use both replacements and traverse the common segment backwards, increasing the length by twice the overlap. Consequently no other component has a contact at $i+1$ or $i+2$, since all intervals have span three. Both those sites must see $z$ by the degree condition. If position $i$ is internal on $Q$, this gives a square on $z$, the first vertex of the replacing passage after $i$, and the sites at $i,i+1$. The analogous square at $i+3$ is forbidden if that position is internal. Thus the only possible interval would span all of $Q$, whereas by connectedness of $W$ each such component must touch an internal site. There is no such component. All internal sites of $Q$ therefore see $z$ directly. Three consecutive such sites would give a square with $z$, proving the assertion in this case too. This completes the induction.

Choose one such passage in each surviving component. Its internal sites give two length-two links from the near feet to actual members of $H$ with separate interiors. Together with the chosen chords this supplies one link of length one or two from every site of $I$ except $`O(k\log(2L))`$, with disjoint interiors off the list.

Each consecutive group of five supplied sites gives a link of length four or eight between members of $H$. Use adjacent sites if the link lengths change, sites at distance two if all lengths are one and sites at distance four if all are two. Equal hub endpoints would give a dyadic cycle, so the endpoints are distinct. Disjoint groups of five give disjoint interiors. The same link count bounds the number of groups by $O(k)$. Splitting $I$ into consecutive disjoint fives, with fewer than five sites left over, now gives

```math
                    g=O(k\log(2L)).
```

This proves assertion 3.

A simpler special case avoids the auxiliary minimality hypothesis. In any Hamiltonian graph of minimum degree three that avoids dyadic cycles, let $P$ be the Hamiltonian cycle, with the option of prescribing one of its edges. Every selected object is a chord. Thus only the final five-site argument is needed, and it gives $`g=O(\sqrt L)`$ without a maximum degree hypothesis.

## Checks, attribution and overlap

The proof uses the local substitution and three-foot observations of [eg09](https://github.com/1337isnot1337/solved-conjectures/blob/746bbf68774c338666991299e37494767a6aac5d/research/erdos-gyarfas-conjecture/CIRCUMFERENCE-GAPS.md), including the middle-term contradiction, following the [chord](https://github.com/EvanDashRust/Conjecture-Killers/blob/48ad6f32419996a8e29cbb0af6085706c614ac37/Research/Erdos64/work/astra63/chord_gap.md) and [longest-path](https://github.com/EvanDashRust/Conjecture-Killers/blob/48ad6f32419996a8e29cbb0af6085706c614ac37/Research/Erdos64/work/astra63/longest_gap.md) arguments of EvanDashRust. See also [equal-length ears](https://github.com/EvanDashRust/Conjecture-Killers/blob/53d3cd27a1f47c977ea599a4dcfbdbb513a27e3d/Research/Erdos64/work/astra63/equal_ears.md). The four-bin exchange uses the ordered exchange convention of eg20 and eg09. Here it excludes **crossing rich pairs** even at arbitrary positive costs by varying both reversed triples. This leaves a bin with only a bounded matching of connections to any remote bin. There is no requirement that all components have bounded order. The simultaneous work [by eg07](https://github.com/1337isnot1337/solved-conjectures/pull/1988) concerns simple ordered graphs and comparisons of weighted exchanges. The [global isometric gap examples](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/astra63/isometric_gaps.md) preclude one stronger shortcut criterion. Assertion 2 retains the dependence on length and degree.

In the Hamiltonian special case [Girão, Kittipassorn and Narayanan, v2](https://arxiv.org/abs/1709.04895v2) and [Wang, Yang, Yu and Zheng, v1](https://arxiv.org/abs/2607.01738v1) study another long cycle at unrestricted maximum degree. Their alternative can itself be Hamiltonian. Our top gap demands a strictly shorter length, with a degree parameter or extra hypotheses. [Zhan, v1, Theorem 2](https://arxiv.org/abs/2609.05468v1) constructs Hamiltonian examples missing an initial range of shorter lengths for prescribed minimum degree. [Merker](https://arxiv.org/abs/1905.09101), [Zamfirescu](https://arxiv.org/abs/2009.00423), and [Cui and Lo](https://arxiv.org/abs/2009.02503) address cycle intervals in 3-connected planar graphs with a circumference lower bound.

Checks on 12 December 2026 UTC supplemented the [earlier source record](EG17-WIDTH.md). Queries included `circumference gap`, `longest cycle / tripods`, `noncrossing diagonals / gap / path`, `terminal path lengths`, `path length gap`, `cycle spectrum / gaps`, `near-spanning cycles` and `longest path / gaps / graph`. [Hexagon](https://hexagonmath.org/api/v1/works?q=circumference%20gap) returned no direct match for the first query. The power-of-two query again found [Fang, 2612.01080v1](https://hexagonmath.org/api/v1/works/2612.01080v1), on covers and restricted graphs. [DataCite](https://api.datacite.org/dois?query=%22cycle%20spectrum%22%20AND%20%22gaps%22) included the Merker paper. The checked [Zenodo](https://zenodo.org/api/records?q=%22cycle%20spectrum%22%20AND%20%22gaps%22), [OpenAIRE](https://api.openaire.eu/search/publications?keywords=%22cycle%20spectrum%22%20AND%20%22gaps%22&format=json) and [GitHub](https://github.com/search?q=%22circumference+gap%22+%22longest%22+graph&type=code) results did not establish another proof of the three statements. The [Proof Foundry entry](https://az9713.github.io/proof-foundry/#erdos-gyarfas-cycle-conjecture) marks its work partial. The [proposed spectrum approach of aibarraza22-web](https://github.com/aibarraza22-web/math/commit/5c491084e95709fa9eaa8050f508727a1e75fd02) includes small cubic samples and a question about gap-freeness. One GitHub code query against EvanDashRust was rate-limited. The external log checked through [9f196076](https://github.com/EvanDashRust/Conjecture-Killers/commit/9f1960760f180424f030c52ff1300efb348921c4) includes separate results on repeated scales through one edge and on infinite blocks. These were bounded searches with incomplete indexing, especially of code and nondefault branches. No priority claim.

I ran [the finite checks](eg17_path_gaps.py) with Python and NetworkX 3.7.

```sh
python3 research/erdos-gyarfas-conjecture/eg17_path_gaps.py
```

The checks exercise the reconnections, monotone subsequences of five, 25,600 delta triples, 26,231 noncrossing diagonal families on four to ten vertices, all 32 five-site patterns and 2,732 preliminary contact configurations on connected graph-atlas interiors of at most six vertices. Exactly one configuration passed all interior hypotheses up to the enumerated terminal order. These tests cover finite parts of the argument.
