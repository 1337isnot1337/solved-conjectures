# Equality in the three-column obstruction

Use the [pivot walk](PIVOTS.md) in a Latin array, so both rows and columns have no repetitions. Suppose a periodic run has $h$ active symbols. Its bipartite graph $B$ joins each probed symbol $s_i$ to the spare $c_{i+1}$. Write $t$ for the number of components of $B$, and call $h+2-t$ the column loss. We saw that the loss is at least three.

**Theorem.** At loss three there are at least eleven active symbols. The graph of rows defined below consists of three simple cycles, each with one distinguished vertex joined to a common center by a single edge. There are no further vertices or edges. The least period of the ordered walk is $2(h+4)$. In particular any periodic run with at most ten active symbols has column loss at least four.

The [explicit example](three.py) attains eleven and period thirty. This is a sharp obstruction for this walk, **not a counterexample** to the near-transversal conjecture. It only prescribes some cells of an array and some starting positions.

## The graph of rows

Call a component of $B$ a class. Write $[x]$ for the class of a symbol or column, distinguishing the two name sets. Thus $[c_i]=[s_{i-1}]$. At step $i$ traverse one edge for row $r_i$, from $[c_i]$ to $[c_{i+1}]$. The row is next used at $j+1$ where $j$ is the next occurrence of $s_i$ after $i$. At this step $c_{j+2}=c_i$ and $[c_{j+1}]=[s_i]$. So the same row always joins the same two classes and reverses direction at each use. This defines a connected multigraph $G$ with classes as vertices and active rows as edges.

At any instant put the two free columns on the ends of the free row edge in their current order. On each other edge put its selected column at the tail of its last traversal, and its selected symbol at the head. These are all in the indicated classes. Each active column and each active symbol occurs once. In particular a class with $a$ columns and $b$ symbols has degree $a+b$, counting loops twice.

The loss is also the *minimum* number of column label repetitions forced by the period alone. The invariant in [the pivot proof](PIVOTS.md) gives one inequality. Conversely give each class $U$ its own independent generator $b_U$ in a free abelian group. Give a column of class $U$ label $b_U$, a symbol there label $-b_U$, and a row between $U,V$ label $-b_U-b_V$. The sum rule holds on every probed cell.

## Counting the branches

Now $t=h-1$. Exactly one class $A$ has two symbols, all others have one. For any consecutive occurrences $i,j$ of a symbol, a change of spare $c_{i+1}\ne c_{j+1}$ implies

```math
s_{i-1}=L(r_i,c_{i+1})\ne L(r_i,c_{j+1})=s_{j+1}.
```

These two distinct symbols are in the same class since $c_{j+2}=c_i$. Hence that class must be $A$. Neither of the two can be the probed symbol $s_i=s_j$, by row uniqueness at steps $i$ and $j+1$. In particular a symbol of $A$ never changes spare, so connectivity within $A$ forces just one column there.

There are no loops. A loop would require two distinct symbols and two distinct columns in its class. The center $A$ has degree three and has three different neighbors. Indeed an edge from $A$ to a fixed class $U$ places the unique symbol of $U$ in the unique column of $A$ when traversed in that direction. Two such rows would violate column uniqueness.

If a class $U$ has more than one column, each such column occurs as the new spare in some change for its unique symbol. The calculation above shows that each change requires a row between $A$ and $U$. Moreover that row takes a symbol of $A$ in the new spare column. There is just one such row, so it can use at most two columns of $U$. The three column losses must therefore come one apiece from the three neighbors of $A$. They all have degree three. All remaining vertices have degree two, with one symbol and one column.

## Why every path returns to its own branch

Call an edge at $A$ a spoke. At each neighbor $U$ of $A$, the two edges other than its spoke have **fixed and distinct** columns at their $U$ ends whenever they carry columns there. For such an edge the other endpoint has only one symbol, so the fixed column follows from row uniqueness. This also applies to the free row, since the previous release places the previous symbol at the second free column in that row. To see distinctness, inspect a time just after the spoke has been traversed into $U$. It carries the unique symbol of $U$, and the other two edges must carry the two different columns.

The walk cannot immediately reverse on the same edge since consecutive rows are different. Also, it cannot pass through $U$ directly from one non-spoke edge to the other. The column $c_{i+1}$ is shared by the arrival at step $i$ and the departure at the next step, contradicting their distinct fixed columns. Thus every visit to $U$ uses its spoke and one other edge.

Depart $A$ for $U$. The other two spokes then carry the two symbols of $A$ and are unavailable until a step probing a symbol of $A$. The walk must follow a non-spoke edge from $U$ and continue through degree-two vertices. It cannot arrive at a different neighbor $V$ of $A$, since then it would have to depart along the spoke of $V$. That spoke would have to be released by the symbol of $V$, whereas it still carries a symbol of $A$. Hence the path returns to $U$. The same argument at all three neighbors gives the asserted form by connectivity.

Each returning cycle has at least three edges. A two-edge cycle via a degree-two vertex would use its unique column twice with the symbol of $U$, in two different rows. This proves $h\ge 2+3+6=11$.

## Period

A trip starts by departing $A$ and ends on returning there. It uses a spoke, goes around one cycle, then takes the same spoke back. Since the two non-spoke edges have distinct fixed columns, the spoke is used on return in the other column of $U$ from the one that was free at departure. Thus the two symbols of $A$ probed on successive returns alternate. The outgoing spoke after a return is the one released by that symbol, namely the spoke used on the return two trips earlier. The three spokes therefore recur in order with period three. Every spoke occurs, by definition of the active rows.

The next trip along the same spoke goes the other way around its cycle. Indeed the spoke releases the column it acquired on its previous return, and this column determines the first non-spoke edge by the fixed-column property. After six trips each cycle has been traversed in each direction, the order of the spokes and the returning symbol have reset, and the ordered free pair is the original one. Each non-spoke row has its original orientation and hence its original entry, while each occupied spoke again holds its original symbol, fixing its entry by row uniqueness. A return of the whole state must preserve both the period-three spoke sequence and the alternating return symbols, so it cannot occur sooner.

If the three cycles have $l_1,l_2,l_3$ internal degree-two vertices, the total length is

```math
2\sum_{i=1}^3(l_i+3)=2(h+4),
\qquad h=5+\sum_{i=1}^3 l_i.
```

Run `python3 research/ryser-brualdi-stein/three.py` from the repository root. The verifier checks row and column uniqueness on the specified support, distinct selected coordinates at each step, the full return state, every support entry and the classes of $B$. The unused cells can be filled with pairwise fresh symbols to give a Latin array. Such a completion need not use just the order of the array many symbols.
