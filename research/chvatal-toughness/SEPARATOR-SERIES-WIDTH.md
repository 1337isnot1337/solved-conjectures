# Two-edge cut classes and a wider complete-interface range

Scope: the balanced complete-interface separator model with q labels and integer reserve t. This is not a proof of Chvátal's toughness conjecture. Written self-audit only; no independent review and no priority claim. Notation and the protected switch are from the [terminal quotient](SEPARATOR-TERMINAL-QUOTIENT.md) and [linear width](SEPARATOR-TERMINAL-WIDTH.md) proofs. We use elementary two-edge cuts, a classical graphic/cographic series relation.

**Result.** Put d=q−t, and suppose q≤2t+1. A disconnected minimum-component support with d≥5 would force
```text
17t ≤ 64d − 192.
```
Thus a connected realization is guaranteed throughout
```text
q ≤ min(2t+1, t + floor((17t+191)/64)).
```
Values d≤4 are already covered separately and need not satisfy the failure inequality. This is a genuine linear-width increase (from excess about t/8 to about 17t/64), still short of all q≤2t+1.

## Cut classes at return vertices

In a supposed minimum nonconnected support, keep all quotient edges of the terminal host C protected and the original spanning trees outside it. Let P be this protected set, fix exterior z, take a terminal K reached from z, let W be the predecessors of z in the protected digraph, and put O=C minus K. Earlier bounds give
```text
v = outside bricks, k0 = outside components, u=v−k0,
s=|P|−2t ≥2,  s≤2d−v−k0−3,
r=|δ_Q(K)|/2 ≥1,  a=d_P(K)/2−t ≥0,
h=s−a−r,  β=ceil(d_P(W)/2) ≤h.
```
Call an O-edge good if its physical slot sees a label in W. Let G be the graph of good edges, let A be their endpoint set and B=O minus A. Put j=|E(Q[O])\setminus E(G)|. The reverse reserve gives
```text
|E(Q[K])|=t+a−r,
|E(Q[O])|=t+h−u,
j≤h−β,   |E(G)|=t+h−u−j>0.
```
The predecessor set of A sees all but at most H0=s+u−β−1 protected slots: the previous degree estimate is d_P(A)/2≥t−u+β+1. We repeat two new restrictions and then strengthen the rank estimate.

For any edge f of the even connected quotient Q, the edges e for which deleting f and e disconnects Q are exactly the bridges of Q−f. Every such bridge separates the two endpoints of f: these are the only odd-degree vertices of Q−f, and each side of a bridge has odd total degree in that graph. In particular at most two of those bridges can meet a given vertex, since the components beyond three distinct incident bridges would require three distinct odd vertices. At an endpoint of f, at most one such bridge can meet it, because the far components can contain only the other odd vertex.

1. If an A vertex v is adjacent to K, then it has exactly one K-cut edge and exactly one incident good edge. Indeed, a K-cut slot f and an incident good slot e can be released if they are not a two-edge cut: the arc from K goes to the current opposite endpoint v (known eligible), and v can use e to reach W and then z and K. Thus every f/e pair at v must be a two-edge cut; the endpoint bridge bound in either order implies both uniqueness assertions.
2. Let A3 be the vertices of good degree at least three. No protected slot incident to K sees a label in the predecessor set of A3. Otherwise release its slot f to reach an A3 vertex. Among three good edges there, one is not a bridge of Q−f, by the two-bridge bound. Release it to return via W, obtaining a mixed switch with the old quotient still connected. Applying reverse reserve to predecessors of A3 (if nonempty) gives $d_P(A3)/2\le h$, because exactly t+h protected slots do not meet K. When A3 is empty this inequality is of course automatic.

For comparison, the same reasoning protects any A vertex on a cycle consisting of good O-edges: any f incident to K is outside that cycle, so a good edge on the cycle is not in a two-edge cut with f. This makes the "robust return" criterion local, not dependent on a full ordinary cycle in the underlying graph. The above two restrictions suffice for the width theorem.

## Cyclic edges after deleting the good returns

Let J be Q with all good O-edges deleted. Count vertices incident to J edges (ignore its isolated vertices) and let g_J be its cycle rank. A cyclic edge f of J incident with K cannot see a predecessor of A: its cycle avoids every good return edge, so release f, reach A, and release an incident good edge without cutting Q. Thus among its cyclic edges only the H0 invisible protected slots and at most j invisible O-edges can occur. Similarly all cyclic edges of Q[K] are among the H0 invisible protected slots. In a simple (2,3)-sparse graph with at most w cyclic edges the cycle rank g has 2g≤max(0,w−1), by deleting bridges and summing sparsity over the remaining nontrivial connected components. It follows that if H0≥1,
```text
g_J + g_K ≤ H0 + j/2 − 1.
```

To bound the active order n_J of J, write n1 for the number of degree-one vertices of G. All A-vertices incident with a K-cut edge are among these leaves. A good-degree-two A vertex with an incident J edge must have at least two invisible O incidences: it has no K-cut edge by restriction 1, and its full quotient degree is even. There are at most j such vertices (each invisible O edge contributes only two endpoint incidences). The remaining A vertices that can meet J are among A3. Hence
```text
n_J ≤ b_C−|A| + n1 + j + |A3|.
```
The degree identity in G gives
```text
n1 = 2|A|−2|E(G)| + Σ_{x∈A3}(d_G(x)−2)
   ≤ 2|A|−2|E(G)| + 2h−2|A3|.
```
If h≥1 this last bound together with the active vertex inequality saves at least one vertex beyond counting 2h: when A3 is nonempty it saves |A3|, and when A3 is empty the degree-excess term is zero, saving 2h instead. Consequently, using |A|=b_C−|K|−|B|, b_C≤t+d−v, and |E(G)|=t+h−u−j,
```text
n_J ≤ 2d − 2k0 − |K| − |B| + 3j − 1       if h≥1.
```
For h=0 the same bound without the final −1 holds.

The number of J-edges is t+a+r+j. Since it has edges, |E(J)|≤n_J−1+g_J. Also |K|≥t+a−r+1−g_K. For H0≥1 and h≥1, substitution gives
```text
2t ≤ 2d−2k0−2a−|B|+2j−3+g_J+g_K
   ≤ 4d−4k0−2a−|B|−β+(5/2)j−8
   ≤ 4d + (5/2)h − 12.
```
In the second inequality we used H0=s+u−β−1 and s≤2d−v−k0−3. In the third we used k0≥1 and j≤h−β. The earlier sparsity bound on O, retaining the h term, independently gives
```text
t ≤ 2d−2v−a+3r+u−s+2g_K−5
  ≤ 8d−24−3h       when H0≥1.
```
Here 2g_K≤H0−1 and r=s−a−h. Multiply the first bound (written t≤2d+5h/4−6) by 12 and the second by 5. The h terms cancel, proving 17t≤64d−192.

For completeness, h=0 gives j=0 and the active-order substitution without the −1 yields t≤2d−11/2 when H0≥1. If H0=0, then r=1,a=u=0, β=s−1, and the elementary preceding bound gives t≤2d−6. Both imply the claimed failure bound for d≥5. No width estimate is used to discard either exceptional parameter case.

## Further local three-slot restrictions

Two-edge cut classes are the usual cycle-equivalence classes (compare [Pritchard–Thurimella](https://arxiv.org/abs/cs/0702113)). In an even connected graph three chosen edges leave it connected exactly when no pair is a two-edge cut: any disconnecting deletion set of size at most three must contain an entire positive even cut of size two. No analogous pair test for four releases is asserted.

If a brick v in B has at least four edges to K, it cannot have an O-neighbor a with at least two good edges. In fact choose the invisible link g=v–a. Since a is an endpoint of g, at most one of its good edges lies in g's class; choose another e. Among the cut links f at v, at most one is in g's class (v is an endpoint of g), and at most two in e's class. Thus one of the four f avoids both classes. Releasing f,g,e gives K→v→a→W→z→K and retains a spanning tree, impossible at minimum. These uses of f and g merely go to their old opposite endpoints, which are automatically eligible.

There is also a reverse-reserve version. Let B_* be the O-bricks not incident with any good edge, each joined by at least three invisible edges to A-bricks of good degree at least four. No protected slot f incident with K can see a predecessor of B_*. Otherwise release f to reach some such v; at most two of its three invisible links are in f's class, so choose a link g to a qualifying A-brick a outside it. At a at most one good edge is in g's class and at most two in f's, so choose a good e outside both. This again yields a mixed switch by three safe releases. The same conclusion already holds for predecessors of A3; therefore the union of these robust return targets satisfies $d_P(A3\cup B_*)/2\le h$ by reverse reserve. This is an additional structural constraint, not a further claimed width threshold.

## Replay

The [standalone checker](check_series_width.js) verifies the inequality algebra on 5,799,496 integer shape tuples. It enumerates 762 small connected simple even quotients and checks 8,682 bridge-pair occurrences, 20,958 deterministic return patterns, 139,101 cyclic-edge/return pairs, and the active-order bound on 4,258 patterns with no direct cut return. It also verifies the precise three-release test as a finite diagnostic. These are not premises or independent review of the theorem.
