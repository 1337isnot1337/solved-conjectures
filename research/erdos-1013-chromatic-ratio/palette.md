# Which vertices have to be shadowed?

Let $`G`$ be a finite simple triangle-free graph of chromatic number $`k`$. Choose $`1\le r\lt k`$, a triangle-free graph $`D`$ with chromatic number $`r`$, and $`S\subseteq V(G)`$. Retain disjoint copies of $`G,D`$. A single shadow cannot be joined to both ends of an edge of $`D`$, since this would create a triangle. We use several shadows with different independent neighbourhoods instead.

For each $`x\in S`$, choose a nonempty family $`\mathcal B_x`$ of independent subsets of $`V(D)`$. Make a separate shadow with neighbourhood $`N_G(x)\cup B`$ for each $`B\in\mathcal B_x`$. Write $`J_{\mathcal B}`$ for this graph. There are no other edges, in particular none between shadows. Both parts of each shadow neighbourhood are independent and anticomplete to each other, so $`J_{\mathcal B}`$ is triangle-free. Its chromatic number lies between $`k`$ and $`k+1`$, since all shadows can receive a fresh colour.

For a proper $`k`$-colouring $`f`$ of $`G`$ and a proper colouring $`g:V(D)\to[k]`$, put

```math
L_f(x)=[k]\setminus f(N_G(x)),\qquad
W(f,A)=\{x:L_f(x)\subseteq A\}.
```

For any $`A\subseteq[k]`$, $`W(f,A)\subseteq f^{-1}(A)`$ since $`f(x)\in L_f(x)`$. A pair $`(f,g)`$ fails to extend precisely when some $`B\in\mathcal B_x`$ satisfies $`x\in W(f,g(B))`$. Indeed, the available colours of that shadow are $`L_f(x)\setminus g(B)`$ and all the shadows can be coloured independently. In particular this tests **all** colourings of $`D`$ with up to $`k`$ colours.

## When does a palette test suffice?

The abstract requirement for $`r`$ colours on a fixed set $`S`$ is

```math
S\cap W(f,A)\ne\varnothing
\quad\text{for every proper }f:V(G)\to[k]
\quad\text{and every }A\in\binom{[k]}r .
```

If all $`\mathcal B_x`$ equal a family $`\mathcal B`$ such that every proper colouring of $`D`$ into $`[k]`$ takes at least $`r`$ values on some $`B\in\mathcal B`$, the requirement is necessary and sufficient for $`\chi(J_{\mathcal B})=k+1`$.

For sufficiency, take any $`r`$ colours in $`g(B)`$ and apply the requirement. For necessity, if $`S`$ misses some $`W(f,A)`$, colour $`D`$ with the $`r`$ colours of $`A`$. Every shadow then has a colour outside $`A`$.

### Two colours at constant cost

Take $`D=K_2\sqcup K_1`$ and use two shadows per selected vertex, each adjacent to the isolated vertex and to a different endpoint of the edge. In a proper colouring at least one of these independent pairs is bichromatic. This gives a triangle-free graph of order

```math
|V(G)|+2|S|+3 .
```

For one colour a single apex works, but every vertex is necessary when $`G`$ is vertex-critical. If $`v\notin S`$, give $`v`$ a private colour in a $`k`$-colouring of $`G`$. All selected shadows can use their originals' colours and the apex can use the private colour.

### More colours

There is a finite construction for every fixed $`r`$. Take $`r`$ disjoint copies of any triangle-free graph of chromatic number $`r`$ and order $`b`$. Use all $`b^r`$ sets formed by choosing one vertex from each copy. In any colouring, successively choose a vertex of a new colour in each copy. At step $`i`$ fewer than $`r`$ colours have been picked and the copy uses at least $`r`$ colours. Each such set is independent. Thus for fixed $`r`$ a transversal of sublinear size would still suffice. For varying $`r`$ the cost of this construction must be taken into account.

## An alternating path for two colours

For a proper $`f`$, choose two colours and let $`T`$ be their union. Put $`P`$ equal to the other $`k-2`$ colours. A vertex of $`T`$ belongs to $`W=W(f,[k]\setminus P)`$ exactly when it sees every colour of $`P`$ outside $`T`$. The vertices in $`T\setminus W`$ have one or more available alternatives in $`P`$. Fix **any** one such alternative $`a(x)`$ for each of them.

There must be a simple path in $`G[T]`$ of the form

```math
w_0,x_1,y_1,x_2,y_2,\ldots,x_m,y_m,w_1 ,
```

where $`w_0,w_1\in W`$, all internal vertices are outside $`W`$, and $`a(x_i)=a(y_i)`$ for every $`i`$. The case $`m=0`$ means an edge of $`W`$. In particular $`W`$ meets both sides of the same connected component, with a prescribed pattern of conflicts on the intervening edges.

**Proof.** Try to use one new colour on an independent set containing $`W`$, and the chosen alternatives elsewhere in $`T`$. Start with $`H=W`$. Whenever a neighbour $`x`$ of $`H`$ has an edge $`xy`$ between two vertices with equal chosen alternatives, add $`y`$ to $`H`$. Take the closure. Each vertex of $`H`$ is reached from $`W`$ by a walk consisting of pairs of steps, the second step of each pair being an equal-alternative edge. Its internal vertices avoid $`W`$ by construction.

If $`H`$ is independent, take $`L=N_{G[T]}(H)`$. No equal-alternative edge can join $`L`$ to a vertex outside $`H`$, by closure. Give $`H`$ the new colour and $`L`$ their alternatives. On the rest of $`T`$ use the new colour on one side of the original bipartition and alternatives on the other. No remaining vertex sees $`H`$. There is no conflict in $`L`$ or across its boundary. This gives a $`(k-1)`$-colouring of $`G`$, impossible.

So an edge joins two vertices of $`H`$. Concatenate the corresponding walks, traversing the second in reverse after using the joining edge. The walk has the required pattern. If either endpoint of the joining edge belongs to $`W`$, take the length-zero walk on that side. Repetitions have even separation because $`G[T]`$ is bipartite. Deleting the segments between repeated occurrences therefore preserves the pattern and leaves an odd simple path. $`\square`$

### What would suffice

On an order-minimising graph, finding $`o(h(k))`$ vertices meeting every set $`W`$ for a pair of colours would prove the limit by the two-shadow construction. The alternating path gives a constraint on possible missed sets. It does not bound the size of a transversal. An ordinary vertex cover would hit every such path **as a path**, but the requirement is to hit the set of possible **endpoints** for each colouring and colour pair. These conditions must not be conflated.
