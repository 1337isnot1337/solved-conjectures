# One edge repairs all colours at orders 43 and 44

**Theorem.** Every minimum proper edge colouring of $`K_{43}`$ and every minimum proper edge colouring of $`K_{44}`$ has wild number 29. In fact, for every prescribed deletion from a one-factorization of $`K_{44}`$, more than one in 200 of the singleton layouts below admit a successful last edge.

This settles two cases of [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1, version 1](https://arxiv.org/html/2610.22142v1#S6). The earlier [wild-number project](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37#results-by-graph-size) reaches all but at most one colour at these orders. We use the [singleton approach](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/absorption/singleton.md) and [marked component counting](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/absorption/marked-components.md) of that project. The changes here let the last edge handle components of up to three triples, price intersections of forbidden blocks across colours, and count covers of the possible endpoints jointly with alternating squares.

## Layouts and repairs

For a fixed colouring, the wild number is the least size of a set of edges whose union with **each** colour class is connected. Complete the 43 ordinary vertices with a root $`z`$. The 43 colour classes of a minimum proper colouring are matchings of size 21, each missing one vertex. Indeed 43 is necessary by capacity and is attained by deleting a point from a one-factorization of $`K_{44}`$. Each vertex misses just one colour. By matching each to $`z`$ in its missing colour we obtain a one-factorization. Conversely one may begin with any such factorization and prescribe any root.

Choose a uniform singleton $`x`$ among the ordinary vertices. Partition the other 42 points uniformly into $`t=14`$ triples. This is a layout. Put a tree on each triple, using 28 wild edges. Contract those trees in each matching, keeping $`x,z`$ separate. The last edge goes from $`x`$ to one of the triple blocks. Since $`z`$ is a leaf before contraction, success is equivalent with or without the root.

Call a set **closed** for a colour if it is a union of its matching edges. Let $`H`$ consist of ordinary triples closed together with $`z`$ by at least one colour. A witnessing colour is a label. The number of labels is $`W=43\cdot21=903`$ and each triple has at most three, one per internal edge. Thus $`301\le m=|H|\le903`$. Write $`Z`$ for the event that no block belongs to $`H`$.

In a colour other than the special colour of $`zx`$, call the component containing $`x`$ the source. Every component contains a triple block. On $`Z`$, any component away from $`x`$ has at least two blocks, since the only possible one-block component there would be closed with $`z`$.

* For the special colour remove the isolated edge $`zx`$. If the remaining graph has $`k`$ components, charge $`2(k-1)`$.
* A nonspecial colour with $`k`$ components has charge $`k-1`$, with one exception. If $`k=2`$ and its source contains one, two or three blocks, call the colour easy and charge zero.

Write $`\Delta`$ for the total charge. To repair an easy colour we must avoid its source. If $`\Delta=0`$, any block outside the union of the easy sources suffices. If $`\Delta=1`$, precisely one other nonspecial colour has two components. Its component away from $`x`$ is the far side $`F`$. Its size in blocks satisfies $`2\le j\le10`$, since its source contains at least four blocks. Any block of $`F`$ outside the easy sources suffices.

On $`Z`$ let the penalty $`B`$ be two if $`\Delta=0`$ and all blocks are covered by easy sources, one if $`\Delta=1`$ and $`F`$ is covered, and zero otherwise. In particular only one far side can demand a penalty in any layout. Writing $`G`$ for the existence of a successful last edge, we obtain pointwise, then in expectation,

```math
2\,\Pr(G)\ge 2\,\Pr(Z)-\mathbb E[1_Z\Delta]-\mathbb E[1_Z B].
```

## The three bounds

The [component calculation](components.md) gives a lower bound $`P`$ on $`\Pr(Z)`$ and an upper bound $`D`$ on $`\mathbb E[1_Z\Delta]`$. It uses the first two moments of the number of forbidden triples within a charged component. A joint inequality over the two planted triples allows each of the 43 colours to use only its actual supply of matching edges. The exterior is left uniform conditional on the support.

The [endpoint calculation](exclusions.md) bounds $`\mathbb E[1_Z B]`$ by $`C`$. It separates singleton exclusions from larger sources. A cover requiring at least two larger sources can be charged to a pair of incomparable sources. For the remaining covers we test a sample of blocks for singleton marks and price the extra exclusions. Many ordinary alternating squares would make some two-colour terms larger. Those same squares force repetitions in the singleton marks, reducing the combined price.

The [exact checker](verify_43.py) evaluates these bounds at all 603 integer counts. In units of $`10^{-12}`$ the minimum rounded-down value of $`2P-D-C`$ is **10,008,569,209**, attained at $`m=735`$. At this count $`P=0.41882718`$, and $`D,C`$ rounded up to the same units are $`0.734909976297`$ and $`0.092735814495`$. The checker rounds the gap separately. It verifies all 144 pair inequalities, enumerates 627 rooted alternating-cycle types and requires the lower bound on the gap to exceed $`1/100`$ everywhere. Thus $`\Pr(G)>1/200`$.

A successful layout uses 29 wild edges. At order 43 a singleton component of any wild edge set fails in its missing colour, and a two-vertex component fails in its internal edge colour. At order 44 at most one singleton is possible, since two fail together for their common edge colour. Two-vertex components still fail. Counting components gives at least 29 edges in either case. Every minimum proper colouring of $`K_{44}`$ is a one-factorization. Deleting and restoring any vertex as the root transfers the upper bound, completing the proof.

See the [source and verification record](audit.md) for earlier results, attribution and review status.

## Reproduction

In a fresh directory containing the checker, use Python 3.12 or newer, Git, tar and a C++20 compiler supporting the undefined-behaviour sanitizer. Run

```sh
git clone https://github.com/NOELOO6/wild-number.git wild-number
python3 verify_43.py wild-number
```

The program extracts the pinned Git revision `94729409d8ef452d4998e4e6e83ae3c95839bf37` to a temporary directory. The numerical optimizer used to propose prices is unnecessary. The verification uses integers and rational arithmetic. This is a computer-assisted proof with no Lean verification. It concerns only the two stated orders.
