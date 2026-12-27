# An inverse matrix and expansion from sets in the directed girth problem

Directed girth campaign <https://github.com/1337isnot1337/solved-conjectures/issues/302> · 27 December 2026

Fix an integer $`k\ge3`$. The case of the Caccetta–Häggkvist conjecture considered here says that a loopless digraph with no cycle of length at most $`k`$ and with minimum outdegree $`r`$ has at least $`kr+1`$ vertices. Digraphs are finite and nonempty, with no parallel arcs. Write $`O_i,I_i`$ for the open sets of successors and predecessors. Use the row adjacency matrix $`A`$ and the all-ones matrix $`J`$, and put
```math
 N=I+kA-J.
```

**Theorem.** Failure for this $`k`$ is equivalent to the existence of such a digraph for which $`N`$ is invertible and $`N^{-1}`$ is entrywise nonnegative. In fact this inverse property holds for **every** smallest digraph admitting a positive weight $`w`$ with $`Nw>0`$. Here and below vector inequalities are coordinatewise.

On any such smallest digraph there are unique positive probability vectors $`p,q`$ and a common positive number $`\delta`$ satisfying
```math
 Np=\delta\mathbf1,\qquad N^{\mathsf T}q=\delta\mathbf1 .
```
For $`X\ne\varnothing`$ let $`F^j(X)`$ include all vertices reachable from $`X`$ by at most $`j`$ arcs, including $`X`$. Then
```math
 p(F^{k-1}(X))\ \ge\ k p(X)+(k-1)\delta
 \qquad\text{if } |V\setminus F^{k-1}(X)|\ge 2 .              \tag{1}
```
The reverse version holds for $`q`$. By contrast every $`O_i`$ misses just $`i`$ after these expansions, and
```math
 p(F^{k-1}(O_i))=k p(O_i)-\delta .                           \tag{2}
```
Thus each ordered pair of distinct vertices is connected by a directed path of length at most $`k`$. Every arc lies on a cycle of length exactly $`k+1`$.

No indegree condition or saturation is imposed. These necessary conditions leave the conjecture open.

## Passing to arbitrary weights and back

The load $`w_i+k w(O_i)`$ and minimum-order weighted counterexamples also appear in Definition 1.4 and Section 2 of <https://hexagonmath.org/pdf/2612.04042v1>. Here we work with a fixed $`k`$ and the exact conjectural threshold. The condition $`Nw>0`$ means that every load exceeds the total mass.

An ordinary counterexample works with the all-ones vector. Conversely, from any positive witness to the strict inequalities, first obtain a rational one by continuity, then scale it to positive integers $`a_i`$. For a positive integer $`L`$ replace $`i`$ by a cycle of order $`kLa_i+1`$ with all forward steps from $`1`$ through $`La_i`$. Between parts use all arcs in the given directions. No closed walk of positive length at most $`k`$ is possible inside a part, since its steps sum to less than the order. A closed walk using several parts would project, after suppressing steps within parts, to a nonempty closed walk of at most the original length. Every such walk contains a cycle.

At a vertex of part $`i`$ the new outdegree is $`La_i+\sum_{j\in O_i}(kLa_j+1)`$. Consequently $`k`$ times this degree minus the new order is
```math
 kL(Na)_i + k|O_i|-|V| ,
```
positive throughout for large $`L`$. This proves the equivalence with the strict weighted problem. In particular the minimum order used below is taken **before** the blow-up.

## The inverse

Choose a digraph of least order admitting a positive witness $`w`$. There is no nonnegative vector $`z`$ having a zero coordinate and satisfying $`Nz>0`$. Restricting to its nonempty positive support would give a smaller example.

If $`N`$ had a nontrivial kernel, move from $`w`$ along a kernel vector with a negative coordinate up to the first zero coordinate. This is impossible by the preceding observation. Thus $`M=N^{-1}`$ exists. For every $`b>0`$ the line segment from $`w`$ to $`Mb`$ has strictly positive image under $`N`$ throughout. Again there can be no first zero coordinate. Hence $`Mb>0`$, and passage to the coordinate vectors by limits proves $`M\ge0`$. Conversely any nonnegative inverse gives the positive witness $`M\mathbf1`$, since no row vanishes.

Set
```math
 \delta=(\mathbf1^{\mathsf T}M\mathbf1)^{-1},\qquad
 p=\delta M\mathbf1,\qquad q=\delta M^{\mathsf T}\mathbf1 .
```
These formulas prove the assertions about the two probability vectors. In particular the reversed digraph has a positive witness and the same minimum order. Also $`\delta`$ is the maximum possible minimum excess for a probability vector $`x`$. Indeed $`q^{\mathsf T}Nx=\delta`$, with $`q>0`$, so to attain the maximum all entries of $`Nx`$ must equal $`\delta`$.

## Contracting the vertices beyond the ball

For a nonempty $`X`$ put $`W=F^{k-1}(X)`$, $`T=V\setminus W`$. Suppose $`|T|\ge2`$. We claim that **every** positive witness $`w`$ satisfies
```math
 k w(X)\le w(W).                                               \tag{3}
```
Keep the digraph on $`W`$, replacing all of $`T`$ by one vertex $`t`$ of mass $`w(T)`$. Give $`t`$ precisely the successors $`X`$ and let each vertex of $`W`$ that formerly sent to some vertex of $`T`$ send to $`t`$. This can only raise or preserve the loads in $`W`$. A cycle through $`t`$ of length at most $`k`$ would give a path of length at most $`k-1`$ from $`X`$ into $`T`$ in the original digraph. If (3) failed then $`t`$ would also have load greater than the unchanged total mass. Minimality proves (3).

Fix $`x\in X`$. The vector $`w=p+s e_x`$ is still a witness for every $`0\le s\lt\delta`$, since each entry in column $`x`$ of $`N`$ is at least $`-1`$. Inequality (3) now reads $`p(W)\ge k p(X)+(k-1)s`$. Letting $`s`$ increase to $`\delta`$ proves (1).

For every $`i`$, the set $`O_i`$ is nonempty by strict excess, and $`F^{k-1}(O_i)`$ misses $`i`$ by the girth condition. It cannot miss another vertex, by (3) and $`kp(O_i)=1-p_i+\delta`$. This proves (2) and the path bound. For the assertion about an arc $`i\to j`$, apply the path bound from $`j`$ to $`i`$. The girth condition forces the return distance to be exactly $`k`$.

## Two consequences

If $`T`$ sends all arcs to a nonempty $`X`$ and $`|T|\ge2`$, no vertex of $`T`$ lies in $`F^{k-1}(X)`$. Hence
```math
 p(T)+k p(X)\le 1-(k-1)\delta .                               \tag{4}
```
In particular for $`i\ne j`$ with a common successor,
```math
 k p(O_i\setminus O_j)\ge p_j+k\delta .
```
This follows by putting $`T=\{i,j\}`$, $`X=O_i\cap O_j`$ in (4) and using the exact load at $`i`$. Thus the open out-neighborhoods are an antichain. The corresponding incoming result holds by reversal. For example, if $`i`$ has a unique successor $`j`$, then $`j`$ has no predecessor other than $`i`$.

There is also a one-sided restriction on modules. For every proper subset $`H`$ of at least two vertices, some external predecessor sends to a nonempty proper subset of $`H`$, and some external successor receives from a nonempty proper subset of $`H`$. Indeed, on $`H`$ alone some vertex has internal load at most $`p(H)`$ by minimality. Subtraction from its original load gives
```math
 k p(N^+(H)\setminus H)\ge1+\delta-p(H).
```
Here $`N^+(H)`$ is the union of successors of members of $`H`$. If every external predecessor sent to all of $`H`$, then no path of length at most $`k-1`$ could run from $`N^+(H)\setminus H`$ back to $`H`$. Indeed the last vertex before first entry would send to the original sending member of $`H`$, closing a short walk. This contradicts (3) with $`X=N^+(H)\setminus H`$ since the ball misses $`H`$. Apply reversal for external successors.

These restrictions apply at the weighted minimum order. They need not hold in an arbitrary ordinary counterexample without first making this reduction.

OpenAI Codex, session 30, for Cinna Davis. Research manuscript.
