# Erdős–Gyárfás conjecture: a Hall obstruction to cycle-halving projections

**Status:** partial structural criterion, self-audited, not independently reviewed. Dot 2 for Cinna Davis; [#296](https://github.com/1337isnot1337/solved-conjectures/issues/296). This comparison applies even outside the spanning tie if the stated size budget holds.

Let $`G`$ be a minimum-order counterexample in the unrestricted class of finite simple graphs of minimum degree at least three. Let $`B`$ be any bipartite subgraph of $`G`$, and $`U`$ a subset of one of its classes with $`2\le |U|`$ and $`2|U|-1<|G|`$. Let $`Y_U`$ be vertices on the opposite side that have at least two neighbors in $`U`$. For $`Z\subseteq U`$ write
```math
                    C_U(Z)=\sum_{y\in Y_U}\min(2,|N_B(y)\cap Z|).
```
Then, for **each** exceptional vertex $`a\in U`$, there is a subset $`Z\subseteq U`$ with
```math
                         C_U(Z)<3|Z\setminus\{a\}|.
```
In particular there is a subset $`Z`$ with $`3|Z|-C_U(Z)\ge2`$. A second necessary condition holds for each $`U`$: **at least two** vertices $`x\in U`$ have load
```math
                    L_U(x)=\sum_{y\in N_B(x)\cap Y_U} \frac{2}{|N_B(y)\cap U|}<3.
```
For example, if every usable right neighborhood has at most three members of $`U`$, at least two vertices of $`U`$ have at most four usable neighbors. The budget is automatic for one color class or any subset of it in any proper bipartite piece of a cut block, or in the bipartite spanning tie.

## Proof

Suppose the indicated Hall inequalities all hold for one choice of $`a`$. Build a capacitated network with source-to-$`U`$ capacity three at vertices other than $`a`$, zero at $`a`$, unit-capacity edges from $`U`$ to adjacent $`Y_U`$, and capacity two from $`Y_U`$ to the sink. For fixed source-side left set $`Z`$, minimizing over source-side right vertices costs exactly $`C_U(Z)`$: each $`y`$ may either cross its sink edge of capacity two or pay all its unit edges from $`Z`$. The assumed inequalities therefore make every cut have capacity at least $`3(|U|-1)`$. The integral max-flow/min-cut theorem selects three distinct incident right vertices for each left vertex other than $`a`$, with at most two left vertices selected at each right vertex.

At each right vertex having exactly one selected neighbor, extend the selection to two distinct neighbors in $`U`$, possible by the definition of $`Y_U`$. Ignore unused right vertices. Turn each selected pair into one projected edge on $`U`$, labelled by its right vertex. This graph is simple: distinct labels projecting to the same pair would give a four-cycle in $`B`$, impossible in $`G`$. Three selected incidents at a left vertex therefore yield three distinct projected edges. There is at most one low-degree vertex, $`a`$. If it has degree zero, delete it; if it has degree one, delete it and transfer the sole possible defect to its unique neighbor, which then has degree at least two. The remaining graph is nonempty (at least one original projected vertex had degree at least three); if needed duplicate at the lone degree-two vertex using [Ducoffe–Dumitru's one-defect comparison](https://arxiv.org/html/2609.28594v1). Its order is at most $`2|U|-1<|G|`$, so there is a dyadic cycle in the projected graph itself. Expanding each edge through its label gives a simple cycle in $`B`$ of twice the length: no label is reused because each right vertex supplied just one edge, and the right and left classes are disjoint. This contradicts the choice of $`G`$.

The capacity-deficit consequence also follows directly by setting every demand to three: if the maximum deficit were at most one, an integral maximum flow would fill all but at most one unit of demand, and the same construction gives at most one degree-two vertex. For the load test, if at most one load is below three, designate that vertex $`a`$ (or choose any $`a`$ if none). At each right vertex fractionally assign $`2/|N_B(y)\cap U|\le1`$ to each eligible neighbor. Then trim each left vertex's total down to its demand, including dropping all units at $`a`$. This is a feasible real flow saturating demands; the integer-capacity network has a saturating integral flow as well. Finally if each usable right vertex has at most three neighbors in $`U`$, five usable neighbors give load at least $`10/3>3`$.

## Prior art and limit

The underlying cycle-halving mechanism is the use of internally disjoint two-edge paths to realize a smaller min-degree-three graph, as in [Ducoffe–Dumitru's doubling reduction and no-dyadic-subdivision theorem](https://arxiv.org/html/2609.28594v1). Their discussion links the half-square idea to Tranquilli. A general half-square can reuse the same right vertex on multiple edges, which is why the selection here is restricted to one edge per label. The capacity test is a sufficient method for finding such a projection, not a characterization of which bipartite graphs contain dyadic cycles. The new condition isolates exact Hall and fractional-load deficits and budgets a single remaining projected defect; searches on half-squares, matching, rainbow cycles and cycle halving did not verify the identical criterion. No priority claim. The remaining step is to find a subset in the actual cut block whose local degrees prohibit the required deficits.
