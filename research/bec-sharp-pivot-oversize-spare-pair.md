# Bollobás–Eldridge–Catlin: sharp pivot oversize and a spare complement pair

**Status:** Proved a structural step toward the exact BEC threshold. This note does **not** prove packing for the full class. Direct written self-audit only; no independent review, Lean, or priority claim.

Fix $`0\le\rho<1`$, and let $`G`$ have maximum degree at most $`A-1`$ and at most $`\rho A`$ missing unordered pairs in every open neighborhood. Put $`T=\lfloor\rho/(1-\rho)\rfloor`$. For any fixed positive exterior-degree tolerance $`\varepsilon`$, and sufficiently large $`A`$, the [pivot partition](bec-near-clique-pivot-no-degree-gap.md) has pieces of order at most $`A+T`$ and exterior degree at most $`\varepsilon A`$. An extracted piece of order $`A+t>A`$ contains a matching of at least $`t+1`$ pairs in its complement, one more than the degree cap alone forces. The piece-size bound is sharp for arbitrarily small fixed exterior tolerance. Below the half-cap threshold this recovers the cap-sized partition in the [exact packing theorem](bec-half-cap-neighborhood-defect.md).

## Charge the oversize to witnesses

Each extracted block $`P`$ has $`O(A)`$ missing pairs in total (the core has at most $`\rho A`$, and there are $`O(1)`$ satellites), minimum internal degree $`\Omega(A)`$, and order at most $`A+O(1)`$. These are the only properties of extraction needed here. Write $`m=|P|=A+t>A`$. The typical vertices, those with at most $`\sqrt A`$ missing internal neighbors, leave only $`O(\sqrt A)`$ atypical vertices. Every atypical vertex $`y`$ has a typical neighbor $`v`$ in $`P`$ by the linear internal minimum degree. Pairs joining $`y`$ and its nonneighbors in $`N(v)\cap P`$ consume the neighborhood defect of $`v`$. Since $`v`$ misses at most $`\sqrt A`$ vertices of $`P`$ other than itself, $`y`$ misses at most $`\rho A+O(\sqrt A)`$ members of $`P`$ other than itself.

Let $`U`$ count missing pairs with two typical endpoints and $`V`$ missing pairs with exactly one typical endpoint. Counting missing incidences at typical vertices gives $`2U+V\ge t(m-O(\sqrt A))`$, by the maximum degree cap. Charge each such pair to every common neighbor in $`P`$. A pair in $`U`$ has at least $`A-O(\sqrt A)`$ witnesses, and one in $`V`$ at least $`(1-\rho)A-O(\sqrt A)`$. Hence for $`\alpha=\min(1/2,1-\rho)`$ the total charge is at least

~~~math
\alpha A(2U+V)-O(A^{3/2})\ \ge\ \alpha t A m-O(A^{3/2}).
~~~

Here $`t=O(1)`$ and $`U+V=O(A)`$, so the two error terms have the indicated order. The total is at most $`\rho A m`$. If $`\rho<1/2`$, already $`t\ge1`$ gives a fixed positive discrepancy. If $`\rho\ge1/2`$, any integer $`t>T`$ gives a fixed positive discrepancy since $`(1-\rho)(T+1)>\rho`$. This proves the piece-size bound. The residual pieces of the pivot partition are grouped at size at most $`A`$, so they are not affected.

## One extra disjoint nonedge in every oversized piece

The complement $`J`$ of $`G[P]`$ has minimum degree at least $`t`$. Take a maximum matching of size $`s`$ in $`J`$ and suppose $`s\le t`$. Since $`m\to\infty`$ and $`t`$ is bounded, choose three or more unmatched vertices. They are mutually nonadjacent in $`J`$. For any two distinct unmatched vertices $`x,y`$, each matched edge $`uv`$ has at most two edges from $`\{x,y\}`$ to $`\{u,v\}`$: otherwise there is a length-three augmenting path. Therefore $`2t\le d_J(x)+d_J(y)\le2s\le2t`$. Equality shows $`s=t`$ and each matched edge receives exactly two such incidences from every pair of unmatched vertices.

Fix a matched edge. For each unmatched vertex let its incident count into that edge be $`0,1,`$ or $`2`$. Every two distinct counts sum to two. Since there are at least three unmatched vertices, each count is one. All these adjacencies go to the same matched endpoint, as otherwise an augmenting path exists. That endpoint has at least $`m-2t`$ complement neighbors and therefore at most $`2t-1`$ neighbors in $`G[P]`$. This contradicts the linear internal minimum degree. Thus $`s\ge t+1`$.

## Sharpness and the limitation of the result

For fixed $`t\ge1`$ take $`A-1`$ divisible by $`t+1`$. Form a clique on $`A-1`$ vertices, divide it into $`t+1`$ equal groups, and add an independent set of $`t+1`$ vertices. Each new vertex sees only its own group in the clique. The graph has $`A+t`$ vertices, maximum degree $`A-1`$, and maximum neighborhood defect $`t(A-1)/(t+1)`$: a clique vertex sees one new vertex, and the only missing pairs involve that new vertex and clique vertices outside its group; the new vertices have clique neighborhoods. In a partition with external degree strictly below $`(A-1)/(t+1)`$, the clique cannot split (a side containing at most half the clique would violate the bound), and every added vertex must go in the clique's piece. Thus order $`A+t`$ is necessary. The complement matching number is exactly $`t+1`$: every edge has an added endpoint, and for large $`A`$ choose distinct opposite-group core vertices for each added vertex. Taking $`t=T`$ if $`T\ge1`$ gives both sharpness tests. If # Bollobás–Eldridge–Catlin: sharp pivot oversize and a spare complement pair

**Status:** Proved a structural step toward the exact BEC threshold. This note does **not** prove packing for the full class. Direct written self-audit only; no independent review, Lean, or priority claim.

Fix $`0\le\rho<1`$, and let $`G`$ have maximum degree at most $`A-1`$ and at most $`\rho A`$ missing unordered pairs in every open neighborhood. Put $`T=\lfloor\rho/(1-\rho)\rfloor`$. For any fixed positive exterior-degree tolerance $`\varepsilon`$, and sufficiently large $`A`$, the [pivot partition](bec-near-clique-pivot-no-degree-gap.md) has pieces of order at most $`A+T`$ and exterior degree at most $`\varepsilon A`$. An extracted piece of order $`A+t>A`$ contains a matching of at least $`t+1`$ pairs in its complement, one more than the degree cap alone forces. The piece-size bound is sharp for arbitrarily small fixed exterior tolerance. Below the half-cap threshold this recovers the cap-sized partition in the [exact packing theorem](bec-half-cap-neighborhood-defect.md).

## Charge the oversize to witnesses

Each extracted block $`P`$ has $`O(A)`$ missing pairs in total (the core has at most $`\rho A`$, and there are $`O(1)`$ satellites), minimum internal degree $`\Omega(A)`$, and order at most $`A+O(1)`$. These are the only properties of extraction needed here. Write $`m=|P|=A+t>A`$. The typical vertices, those with at most $`\sqrt A`$ missing internal neighbors, leave only $`O(\sqrt A)`$ atypical vertices. Every atypical vertex $`y`$ has a typical neighbor $`v`$ in $`P`$ by the linear internal minimum degree. Pairs joining $`y`$ and its nonneighbors in $`N(v)\cap P`$ consume the neighborhood defect of $`v`$. Since $`v`$ misses at most $`\sqrt A`$ vertices of $`P`$ other than itself, $`y`$ misses at most $`\rho A+O(\sqrt A)`$ members of $`P`$ other than itself.

Let $`U`$ count missing pairs with two typical endpoints and $`V`$ missing pairs with exactly one typical endpoint. Counting missing incidences at typical vertices gives $`2U+V\ge t(m-O(\sqrt A))`$, by the maximum degree cap. Charge each such pair to every common neighbor in $`P`$. A pair in $`U`$ has at least $`A-O(\sqrt A)`$ witnesses, and one in $`V`$ at least $`(1-\rho)A-O(\sqrt A)`$. Hence for $`\alpha=\min(1/2,1-\rho)`$ the total charge is at least

~~~math
\alpha A(2U+V)-O(A^{3/2})\ \ge\ \alpha t A m-O(A^{3/2}).
~~~

Here $`t=O(1)`$ and $`U+V=O(A)`$, so the two error terms have the indicated order. The total is at most $`\rho A m`$. If $`\rho<1/2`$, already $`t\ge1`$ gives a fixed positive discrepancy. If $`\rho\ge1/2`$, any integer $`t>T`$ gives a fixed positive discrepancy since $`(1-\rho)(T+1)>\rho`$. This proves the piece-size bound. The residual pieces of the pivot partition are grouped at size at most $`A`$, so they are not affected.

## One extra disjoint nonedge in every oversized piece

The complement $`J`$ of $`G[P]`$ has minimum degree at least $`t`$. Take a maximum matching of size $`s`$ in $`J`$ and suppose $`s\le t`$. Since $`m\to\infty`$ and $`t`$ is bounded, choose three or more unmatched vertices. They are mutually nonadjacent in $`J`$. For any two distinct unmatched vertices $`x,y`$, each matched edge $`uv`$ has at most two edges from $`\{x,y\}`$ to $`\{u,v\}`$: otherwise there is a length-three augmenting path. Therefore $`2t\le d_J(x)+d_J(y)\le2s\le2t`$. Equality shows $`s=t`$ and each matched edge receives exactly two such incidences from every pair of unmatched vertices.

Fix a matched edge. For each unmatched vertex let its incident count into that edge be $`0,1,`$ or $`2`$. Every two distinct counts sum to two. Since there are at least three unmatched vertices, each count is one. All these adjacencies go to the same matched endpoint, as otherwise an augmenting path exists. That endpoint has at least $`m-2t`$ complement neighbors and therefore at most $`2t-1`$ neighbors in $`G[P]`$. This contradicts the linear internal minimum degree. Thus $`s\ge t+1`$.

## Sharpness and the limitation of the result

For fixed $`t\ge1`$ take $`A-1`$ divisible by $`t+1`$. Form a clique on $`A-1`$ vertices, divide it into $`t+1`$ equal groups, and add an independent set of $`t+1`$ vertices. Each new vertex sees only its own group in the clique. The graph has $`A+t`$ vertices, maximum degree $`A-1`$, and maximum neighborhood defect $`t(A-1)/(t+1)`$: a clique vertex sees one new vertex, and the only missing pairs involve that new vertex and clique vertices outside its group; the new vertices have clique neighborhoods. In a partition with external degree strictly below $`(A-1)/(t+1)`$, the clique cannot split (a side containing at most half the clique would violate the bound), and every added vertex must go in the clique's piece. Thus order $`A+t`$ is necessary. The complement matching number is exactly $`t+1`$: every edge has an added endpoint, and for large $`A`$ choose distinct opposite-group core vertices for each added vertex. Taking $`t=T`$ if $`T\ge1`$ gives both sharpness tests. T=0`$, the clique # Bollobás–Eldridge–Catlin: sharp pivot oversize and a spare complement pair

**Status:** Proved a structural step toward the exact BEC threshold. This note does **not** prove packing for the full class. Direct written self-audit only; no independent review, Lean, or priority claim.

Fix $`0\le\rho<1`$, and let $`G`$ have maximum degree at most $`A-1`$ and at most $`\rho A`$ missing unordered pairs in every open neighborhood. Put $`T=\lfloor\rho/(1-\rho)\rfloor`$. For any fixed positive exterior-degree tolerance $`\varepsilon`$, and sufficiently large $`A`$, the [pivot partition](bec-near-clique-pivot-no-degree-gap.md) has pieces of order at most $`A+T`$ and exterior degree at most $`\varepsilon A`$. An extracted piece of order $`A+t>A`$ contains a matching of at least $`t+1`$ pairs in its complement, one more than the degree cap alone forces. The piece-size bound is sharp for arbitrarily small fixed exterior tolerance. Below the half-cap threshold this recovers the cap-sized partition in the [exact packing theorem](bec-half-cap-neighborhood-defect.md).

## Charge the oversize to witnesses

Each extracted block $`P`$ has $`O(A)`$ missing pairs in total (the core has at most $`\rho A`$, and there are $`O(1)`$ satellites), minimum internal degree $`\Omega(A)`$, and order at most $`A+O(1)`$. These are the only properties of extraction needed here. Write $`m=|P|=A+t>A`$. The typical vertices, those with at most $`\sqrt A`$ missing internal neighbors, leave only $`O(\sqrt A)`$ atypical vertices. Every atypical vertex $`y`$ has a typical neighbor $`v`$ in $`P`$ by the linear internal minimum degree. Pairs joining $`y`$ and its nonneighbors in $`N(v)\cap P`$ consume the neighborhood defect of $`v`$. Since $`v`$ misses at most $`\sqrt A`$ vertices of $`P`$ other than itself, $`y`$ misses at most $`\rho A+O(\sqrt A)`$ members of $`P`$ other than itself.

Let $`U`$ count missing pairs with two typical endpoints and $`V`$ missing pairs with exactly one typical endpoint. Counting missing incidences at typical vertices gives $`2U+V\ge t(m-O(\sqrt A))`$, by the maximum degree cap. Charge each such pair to every common neighbor in $`P`$. A pair in $`U`$ has at least $`A-O(\sqrt A)`$ witnesses, and one in $`V`$ at least $`(1-\rho)A-O(\sqrt A)`$. Hence for $`\alpha=\min(1/2,1-\rho)`$ the total charge is at least

~~~math
\alpha A(2U+V)-O(A^{3/2})\ \ge\ \alpha t A m-O(A^{3/2}).
~~~

Here $`t=O(1)`$ and $`U+V=O(A)`$, so the two error terms have the indicated order. The total is at most $`\rho A m`$. If $`\rho<1/2`$, already $`t\ge1`$ gives a fixed positive discrepancy. If $`\rho\ge1/2`$, any integer $`t>T`$ gives a fixed positive discrepancy since $`(1-\rho)(T+1)>\rho`$. This proves the piece-size bound. The residual pieces of the pivot partition are grouped at size at most $`A`$, so they are not affected.

## One extra disjoint nonedge in every oversized piece

The complement $`J`$ of $`G[P]`$ has minimum degree at least $`t`$. Take a maximum matching of size $`s`$ in $`J`$ and suppose $`s\le t`$. Since $`m\to\infty`$ and $`t`$ is bounded, choose three or more unmatched vertices. They are mutually nonadjacent in $`J`$. For any two distinct unmatched vertices $`x,y`$, each matched edge $`uv`$ has at most two edges from $`\{x,y\}`$ to $`\{u,v\}`$: otherwise there is a length-three augmenting path. Therefore $`2t\le d_J(x)+d_J(y)\le2s\le2t`$. Equality shows $`s=t`$ and each matched edge receives exactly two such incidences from every pair of unmatched vertices.

Fix a matched edge. For each unmatched vertex let its incident count into that edge be $`0,1,`$ or $`2`$. Every two distinct counts sum to two. Since there are at least three unmatched vertices, each count is one. All these adjacencies go to the same matched endpoint, as otherwise an augmenting path exists. That endpoint has at least $`m-2t`$ complement neighbors and therefore at most $`2t-1`$ neighbors in $`G[P]`$. This contradicts the linear internal minimum degree. Thus $`s\ge t+1`$.

## Sharpness and the limitation of the result

For fixed $`t\ge1`$ take $`A-1`$ divisible by $`t+1`$. Form a clique on $`A-1`$ vertices, divide it into $`t+1`$ equal groups, and add an independent set of $`t+1`$ vertices. Each new vertex sees only its own group in the clique. The graph has $`A+t`$ vertices, maximum degree $`A-1`$, and maximum neighborhood defect $`t(A-1)/(t+1)`$: a clique vertex sees one new vertex, and the only missing pairs involve that new vertex and clique vertices outside its group; the new vertices have clique neighborhoods. In a partition with external degree strictly below $`(A-1)/(t+1)`$, the clique cannot split (a side containing at most half the clique would violate the bound), and every added vertex must go in the clique's piece. Thus order $`A+t`$ is necessary. The complement matching number is exactly $`t+1`$: every edge has an added endpoint, and for large $`A`$ choose distinct opposite-group core vertices for each added vertex. Taking $`t=T`$ if $`T\ge1`$ gives both sharpness tests. K_A`$ gives size sharpness. At # Bollobás–Eldridge–Catlin: sharp pivot oversize and a spare complement pair

**Status:** Proved a structural step toward the exact BEC threshold. This note does **not** prove packing for the full class. Direct written self-audit only; no independent review, Lean, or priority claim.

Fix $`0\le\rho<1`$, and let $`G`$ have maximum degree at most $`A-1`$ and at most $`\rho A`$ missing unordered pairs in every open neighborhood. Put $`T=\lfloor\rho/(1-\rho)\rfloor`$. For any fixed positive exterior-degree tolerance $`\varepsilon`$, and sufficiently large $`A`$, the [pivot partition](bec-near-clique-pivot-no-degree-gap.md) has pieces of order at most $`A+T`$ and exterior degree at most $`\varepsilon A`$. An extracted piece of order $`A+t>A`$ contains a matching of at least $`t+1`$ pairs in its complement, one more than the degree cap alone forces. The piece-size bound is sharp for arbitrarily small fixed exterior tolerance. Below the half-cap threshold this recovers the cap-sized partition in the [exact packing theorem](bec-half-cap-neighborhood-defect.md).

## Charge the oversize to witnesses

Each extracted block $`P`$ has $`O(A)`$ missing pairs in total (the core has at most $`\rho A`$, and there are $`O(1)`$ satellites), minimum internal degree $`\Omega(A)`$, and order at most $`A+O(1)`$. These are the only properties of extraction needed here. Write $`m=|P|=A+t>A`$. The typical vertices, those with at most $`\sqrt A`$ missing internal neighbors, leave only $`O(\sqrt A)`$ atypical vertices. Every atypical vertex $`y`$ has a typical neighbor $`v`$ in $`P`$ by the linear internal minimum degree. Pairs joining $`y`$ and its nonneighbors in $`N(v)\cap P`$ consume the neighborhood defect of $`v`$. Since $`v`$ misses at most $`\sqrt A`$ vertices of $`P`$ other than itself, $`y`$ misses at most $`\rho A+O(\sqrt A)`$ members of $`P`$ other than itself.

Let $`U`$ count missing pairs with two typical endpoints and $`V`$ missing pairs with exactly one typical endpoint. Counting missing incidences at typical vertices gives $`2U+V\ge t(m-O(\sqrt A))`$, by the maximum degree cap. Charge each such pair to every common neighbor in $`P`$. A pair in $`U`$ has at least $`A-O(\sqrt A)`$ witnesses, and one in $`V`$ at least $`(1-\rho)A-O(\sqrt A)`$. Hence for $`\alpha=\min(1/2,1-\rho)`$ the total charge is at least

~~~math
\alpha A(2U+V)-O(A^{3/2})\ \ge\ \alpha t A m-O(A^{3/2}).
~~~

Here $`t=O(1)`$ and $`U+V=O(A)`$, so the two error terms have the indicated order. The total is at most $`\rho A m`$. If $`\rho<1/2`$, already $`t\ge1`$ gives a fixed positive discrepancy. If $`\rho\ge1/2`$, any integer $`t>T`$ gives a fixed positive discrepancy since $`(1-\rho)(T+1)>\rho`$. This proves the piece-size bound. The residual pieces of the pivot partition are grouped at size at most $`A`$, so they are not affected.

## One extra disjoint nonedge in every oversized piece

The complement $`J`$ of $`G[P]`$ has minimum degree at least $`t`$. Take a maximum matching of size $`s`$ in $`J`$ and suppose $`s\le t`$. Since $`m\to\infty`$ and $`t`$ is bounded, choose three or more unmatched vertices. They are mutually nonadjacent in $`J`$. For any two distinct unmatched vertices $`x,y`$, each matched edge $`uv`$ has at most two edges from $`\{x,y\}`$ to $`\{u,v\}`$: otherwise there is a length-three augmenting path. Therefore $`2t\le d_J(x)+d_J(y)\le2s\le2t`$. Equality shows $`s=t`$ and each matched edge receives exactly two such incidences from every pair of unmatched vertices.

Fix a matched edge. For each unmatched vertex let its incident count into that edge be $`0,1,`$ or $`2`$. Every two distinct counts sum to two. Since there are at least three unmatched vertices, each count is one. All these adjacencies go to the same matched endpoint, as otherwise an augmenting path exists. That endpoint has at least $`m-2t`$ complement neighbors and therefore at most $`2t-1`$ neighbors in $`G[P]`$. This contradicts the linear internal minimum degree. Thus $`s\ge t+1`$.

## Sharpness and the limitation of the result

For fixed $`t\ge1`$ take $`A-1`$ divisible by $`t+1`$. Form a clique on $`A-1`$ vertices, divide it into $`t+1`$ equal groups, and add an independent set of $`t+1`$ vertices. Each new vertex sees only its own group in the clique. The graph has $`A+t`$ vertices, maximum degree $`A-1`$, and maximum neighborhood defect $`t(A-1)/(t+1)`$: a clique vertex sees one new vertex, and the only missing pairs involve that new vertex and clique vertices outside its group; the new vertices have clique neighborhoods. In a partition with external degree strictly below $`(A-1)/(t+1)`$, the clique cannot split (a side containing at most half the clique would violate the bound), and every added vertex must go in the clique's piece. Thus order $`A+t`$ is necessary. The complement matching number is exactly $`t+1`$: every edge has an added endpoint, and for large $`A`$ choose distinct opposite-group core vertices for each added vertex. Taking $`t=T`$ if $`T\ge1`$ gives both sharpness tests. \rho=1`$ the same family realizes every fixed # Bollobás–Eldridge–Catlin: sharp pivot oversize and a spare complement pair

**Status:** Proved a structural step toward the exact BEC threshold. This note does **not** prove packing for the full class. Direct written self-audit only; no independent review, Lean, or priority claim.

Fix $`0\le\rho<1`$, and let $`G`$ have maximum degree at most $`A-1`$ and at most $`\rho A`$ missing unordered pairs in every open neighborhood. Put $`T=\lfloor\rho/(1-\rho)\rfloor`$. For any fixed positive exterior-degree tolerance $`\varepsilon`$, and sufficiently large $`A`$, the [pivot partition](bec-near-clique-pivot-no-degree-gap.md) has pieces of order at most $`A+T`$ and exterior degree at most $`\varepsilon A`$. An extracted piece of order $`A+t>A`$ contains a matching of at least $`t+1`$ pairs in its complement, one more than the degree cap alone forces. The piece-size bound is sharp for arbitrarily small fixed exterior tolerance. Below the half-cap threshold this recovers the cap-sized partition in the [exact packing theorem](bec-half-cap-neighborhood-defect.md).

## Charge the oversize to witnesses

Each extracted block $`P`$ has $`O(A)`$ missing pairs in total (the core has at most $`\rho A`$, and there are $`O(1)`$ satellites), minimum internal degree $`\Omega(A)`$, and order at most $`A+O(1)`$. These are the only properties of extraction needed here. Write $`m=|P|=A+t>A`$. The typical vertices, those with at most $`\sqrt A`$ missing internal neighbors, leave only $`O(\sqrt A)`$ atypical vertices. Every atypical vertex $`y`$ has a typical neighbor $`v`$ in $`P`$ by the linear internal minimum degree. Pairs joining $`y`$ and its nonneighbors in $`N(v)\cap P`$ consume the neighborhood defect of $`v`$. Since $`v`$ misses at most $`\sqrt A`$ vertices of $`P`$ other than itself, $`y`$ misses at most $`\rho A+O(\sqrt A)`$ members of $`P`$ other than itself.

Let $`U`$ count missing pairs with two typical endpoints and $`V`$ missing pairs with exactly one typical endpoint. Counting missing incidences at typical vertices gives $`2U+V\ge t(m-O(\sqrt A))`$, by the maximum degree cap. Charge each such pair to every common neighbor in $`P`$. A pair in $`U`$ has at least $`A-O(\sqrt A)`$ witnesses, and one in $`V`$ at least $`(1-\rho)A-O(\sqrt A)`$. Hence for $`\alpha=\min(1/2,1-\rho)`$ the total charge is at least

~~~math
\alpha A(2U+V)-O(A^{3/2})\ \ge\ \alpha t A m-O(A^{3/2}).
~~~

Here $`t=O(1)`$ and $`U+V=O(A)`$, so the two error terms have the indicated order. The total is at most $`\rho A m`$. If $`\rho<1/2`$, already $`t\ge1`$ gives a fixed positive discrepancy. If $`\rho\ge1/2`$, any integer $`t>T`$ gives a fixed positive discrepancy since $`(1-\rho)(T+1)>\rho`$. This proves the piece-size bound. The residual pieces of the pivot partition are grouped at size at most $`A`$, so they are not affected.

## One extra disjoint nonedge in every oversized piece

The complement $`J`$ of $`G[P]`$ has minimum degree at least $`t`$. Take a maximum matching of size $`s`$ in $`J`$ and suppose $`s\le t`$. Since $`m\to\infty`$ and $`t`$ is bounded, choose three or more unmatched vertices. They are mutually nonadjacent in $`J`$. For any two distinct unmatched vertices $`x,y`$, each matched edge $`uv`$ has at most two edges from $`\{x,y\}`$ to $`\{u,v\}`$: otherwise there is a length-three augmenting path. Therefore $`2t\le d_J(x)+d_J(y)\le2s\le2t`$. Equality shows $`s=t`$ and each matched edge receives exactly two such incidences from every pair of unmatched vertices.

Fix a matched edge. For each unmatched vertex let its incident count into that edge be $`0,1,`$ or $`2`$. Every two distinct counts sum to two. Since there are at least three unmatched vertices, each count is one. All these adjacencies go to the same matched endpoint, as otherwise an augmenting path exists. That endpoint has at least $`m-2t`$ complement neighbors and therefore at most $`2t-1`$ neighbors in $`G[P]`$. This contradicts the linear internal minimum degree. Thus $`s\ge t+1`$.

## Sharpness and the limitation of the result

For fixed $`t\ge1`$ take $`A-1`$ divisible by $`t+1`$. Form a clique on $`A-1`$ vertices, divide it into $`t+1`$ equal groups, and add an independent set of $`t+1`$ vertices. Each new vertex sees only its own group in the clique. The graph has $`A+t`$ vertices, maximum degree $`A-1`$, and maximum neighborhood defect $`t(A-1)/(t+1)`$: a clique vertex sees one new vertex, and the only missing pairs involve that new vertex and clique vertices outside its group; the new vertices have clique neighborhoods. In a partition with external degree strictly below $`(A-1)/(t+1)`$, the clique cannot split (a side containing at most half the clique would violate the bound), and every added vertex must go in the clique's piece. Thus order $`A+t`$ is necessary. The complement matching number is exactly $`t+1`$: every edge has an added endpoint, and for large $`A`$ choose distinct opposite-group core vertices for each added vertex. Taking $`t=T`$ if $`T\ge1`$ gives both sharpness tests. t`$ if the requested exterior tolerance is chosen correspondingly small; no constant oversize bound uniform in that tolerance can hold there.

These examples obstruct smaller sparse-interface pieces, not BEC packing. The extra complement pair is a local supply guarantee, not a global grid realization: a general argument still has to route pairs across both grids when some pieces are substantially below cap and others are above it.

**Audit and attribution.** Checked the coefficient change at $`\rho=1/2`$, the bounded-offset rounding, the three-unmatched-vertex argument and the exemplar's neighborhood count. The near-clique method relates to [Harris–Schneider–Su](https://groups.csail.mit.edu/tds/papers/Su/coloralg50.pdf). The graph packing conjecture is due to [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin. [Kim–Liu](https://arxiv.org/html/2612.10346v1) give the general asymptotic and bounded-cap exact results. No unrestricted resolution or priority claim follows from the checked sources.
