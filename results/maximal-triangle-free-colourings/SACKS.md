# A maximal triangle-free colouring below the continuum

OpenAI Codex, 27 December 2026

In [Question 4 at the 2022 Winter School](https://www.winterschool.eu/files/1311-Problem_Session.pdf#page=2), Chris Lambie-Hanson asks in particular whether the minimum size of a maximal triangle-free colouring by countably many colours can consistently be less than the continuum. We prove that it can. The example also satisfies the extra requirement of [Lambie-Hanson and Soukup, Problem 5.4](https://arxiv.org/pdf/2002.02480v2#page=15).

**Theorem.** Assume CH and fix $`b:\omega\to\omega`$ with $`b(n)\ge3`$ and $`b(n)\to\infty`$. There is a colouring $`c:[\omega_1]^2\to\omega`$ such that after forcing with the countable-support product of $`\aleph_2`$ Sacks forcings all of the following hold.

1. There is no monochromatic triangle. For every $`\beta\lt\omega_1`$ and $`n\in\omega`$ there are at most $`b(n)`$ ordinals $`y\lt\beta`$ with $`c(y,\beta)=n`$.
2. For every $`d:\omega_1\to\omega`$ there are $`x\lt y`$ with $`d(x)=c(x,y)=d(y)`$. Thus no triangle-free colouring on a strictly larger set extends $`c`$.
3. No uncountable $`X\subseteq\omega_1`$ admits labels $`r_x\in 2^\omega`$ such that $`r_x(n)\ne r_y(n)`$ whenever $`x,y\in X`$ and $`c(x,y)=n`$.

In particular the least size is $`\aleph_1\lt 2^{\aleph_0}`$ in this model. A countable set always has a collision-free $`d`$ by injectivity. The consistency strength needed is just that of ZFC.

The difficulty in (2) is to fill an entire column, including the vertices left over after choosing witnesses against $`d`$. We use an auxiliary colouring to bound the number of vertices that cannot be put freely into new colour classes. To deal with a name for $`d`$, we choose several witnesses simultaneously, one for each relevant possibility at a finite stage of a fusion. Requirement (3) will use two further places in a class. The construction allows $`b`$ to grow arbitrarily slowly.

## Forcing facts

Write $`S_I`$ for the countable-support product on $`I`$. A condition assigns perfect subtrees of $`2^{\lt\omega}`$ to countably many coordinates, with the full tree elsewhere. A stronger condition gives subtrees. A perfect tree has splitting extensions above every node. At depth $`j`$ in its splitting structure we use the front of size $`2^j`$ obtained by taking the two successors at each of the first $`j`$ successive splits along a branch. For $`j=0`$ use just the root.

Fix a condition $`u`$, a finite $`F\subseteq I`$ and a depth $`j`$. A **choice** $`t`$ selects one front node at each coordinate of $`F`$. Write $`u_t`$ for the condition restricted to the corresponding cones there. The $`u_t`$ form a finite maximal antichain below $`u`$. We preserve these fronts when refining by retaining a perfect subtree within every one of these cones.

Here are the forcing facts we use and the details of the finite refinements.

* One can decide an ordinal name separately on each choice while preserving the fronts. Visit the choices successively. Strengthen the current restriction to decide the name, replacing the selected cones by the strengthened cones, retaining all other cones and applying the strengthening off $`F`$ everywhere. Previous decisions persist.
* A decreasing sequence preserving the stage fronts has a fusion if the finite coordinate sets increase to cover all supports and the depths tend to infinity. At each coordinate the intersection retains arbitrarily many successive splitting levels above its stem and every surviving node has a splitting extension. The union of the supports is countable. In particular one can arrange that at stage $`i`$ the number of choices is at most $`i+1`$. For instance take depth $`j`$ and at most $`j`$ coordinates where $`j`$ is largest with $`2^{j^2}\le i+1`$. Use a growing list of coordinates from enumerations of the supports so far, dovetailing so each eventually appears. This can be done by ordering the pairs (stage, position) diagonally and using the first $`j`$ pairs whose stages have already occurred, ignoring repetitions.
* Applying these decisions to a sequence of ordinal names gives finite ground-model sets of size at most $`i+1`$ containing its respective entries, below a single strengthening. This proves preservation of $`\omega_1`$, pointwise bounding for functions in $`\omega^\omega`$, and the finite lists used below. In particular no countable sequence cofinal in the old $`\omega_1`$ is added.
* Under CH, $`S_{\omega_2}`$ has the $`\aleph_2`$-chain condition. The generalized $`\Delta`$-system lemma gives a subfamily of $`\aleph_2`$ countable supports with common root from any family of $`\aleph_2`$ conditions. There are at most $`(2^{\aleph_0})^{\aleph_0}=\aleph_1`$ restrictions to the root, so two conditions agree there. Thus $`\omega_2`$ is preserved, and the $`\omega_2`$ coordinate reals are pairwise distinct by density.
* Consequently to rule out a collision-free $`d`$ it suffices to rule one out in $`S=S_{\omega_1}`$. Below a condition forcing such a $`d`$, take a maximal antichain deciding each $`d(y)`$. The union of all their supports and the original support has size at most $`\aleph_1`$. Enlarge to that size and reindex. The product on these coordinates is a complete factor, and the values and absence of collisions are absolute to the remaining extension.

We use one ultrafilter preservation result. Fix a ground-model Ramsey ultrafilter $`U`$ on $`\omega`$. Under CH one exists by taking a tower of infinite sets decreasing modulo finite sets through $`\omega_1`$ stages. List all subsets of $`\omega`$ and two-colourings of pairs. At each stage take an infinite pseudointersection of the countably many predecessors by diagonalisation, decide the next subset by thinning to one side, then thin to a homogeneous set by Ramsey's theorem. Supersets modulo finite of members of the tower give $`U`$.

In an $`S`$-extension the upward closure $`U^*`$ of the ground $`U`$ is an ultrafilter. This is the part of [Zapletal, Claim 8.4.14](https://people.clas.ufl.edu/zapletal/files/t3.pdf#page=153) we need. The forcing there is the product of two copies of $`S`$, isomorphic to $`S`$ by reindexing. In particular whenever $`B\notin U^*`$, there is a **ground** $`D\in U`$ disjoint from $`B`$.

### Simultaneous decisions

For the chosen fronts of $`u\in S`$, use an auxiliary product $`Q`$. Off $`F`$ take the old factors below $`u`$. At each coordinate in $`F`$ take a separate factor for **each** front node, restricted to its cone. Splitting these finitely many coordinates leaves a countable-support product below a condition on an index set of size $`\aleph_1`$. The preceding preservation and bounding arguments apply to it.

For fixed $`t`$, projection to the shared coordinates and the factors selected by $`t`$ gives the entire forcing below $`u_t`$. It is a direct factor. Thus in a $`Q`$-extension we can read one $`S`$-generic per choice, each giving its own interpretation of the names, with the unsplit coordinates shared. If a $`Q`$-condition decides a statement about a projected value of a function or membership in a projected set, with ground arguments, its projection forces the same decision. Otherwise an opposite strengthening in that factor would lift to the product. We use this also for unboundedness in $`\omega_1`$, which is absolute between these extensions.

Reunite the strengthened cones on each coordinate in $`F`$ and use the strengthened common factors off $`F`$. This gives a refinement $`v`$ of $`u`$ preserving the fronts, with $`v_t`$ exactly the corresponding projection of the $`Q`$-condition. In this way relations **between** the different interpretations can be used to find finite ground data. Only the individual decisions and ground relations on those data are needed after reunion.

## An auxiliary colouring with many simultaneous choices

By CH construct $`a:[\omega_1]^2\to\omega`$ with the following property in every $`\omega_1`$-preserving, $`\omega^\omega`$-bounding extension. Given an infinite sequence of pairwise disjoint nonempty finite sets $`s_i`$ of ordinals below $`\omega_1`$ and $`n\in\omega`$, for all sufficiently large $`\beta\lt\omega_1`$ there are infinitely many $`i`$ with

```math
s_i\subseteq\beta,\qquad a(x,\beta)=n\quad(x\in s_i).
\tag{4}
```

For each countably infinite $`\alpha\lt\omega_1`$ fix codes in $`\omega`$ for its finite subsets. List all ground triples $`(\alpha,g,n)`$ with $`g\in\omega^\omega`$ in order type $`\omega_1`$. At $`\beta`$, visit every triple with index and $`\alpha`$ below $`\beta`$ infinitely often in a countable schedule. At a visit, let $`m`$ be the finite number of vertices already assigned in this column. For each $`i\le m`$ take all sets with code at most $`g(i)`$ in $`\alpha`$. Assign $`n`$ to every still unassigned vertex in their union. Finish arbitrarily.

In the extension, put the given sequence inside some countably infinite $`\alpha`$ and choose a ground function bounding its codes pointwise, changing finitely many values of an eventual bound if needed. At each visit at least one of the first $`m+1`$ sets misses the old vertices. It is entirely assigned then and never reused in this argument, proving (4).

It follows that for any $`c`$ satisfying the column bound in (1), and any finite family of unbounded subsets $`H_1,\ldots,H_l`$ of $`\omega_1`$ in such an extension, we can choose distinct $`w_i\in H_i`$ with

```math
a(w_i,w_j)=n,\qquad c(w_i,w_j)\ne n \quad(i\ne j).
\tag{5}
```

Induct on $`l`$, the empty and singleton cases being immediate. Choose countably many disjoint transversals for the first $`l-1`$ sets by induction, cutting off the previously chosen vertices each time. Choose $`w_l\in H_l`$ high enough for (4). Infinitely many transversals work for $`a`$, and only finitely many can hit the earlier colour-$`n`$ neighbours of $`w_l`$ in $`c`$. This proves (5).

## The recursion in the ground model

Each column $`e(y)=c(y,\beta)`$ for $`y\lt\beta`$ will satisfy the following rules for each $`n`$. Put $`D_n=e^{-1}(n)`$.

* $`|D_n|\le b(n)`$, and no pair in $`D_n`$ has old $`c`$-colour $`n`$.
* After deleting at most two vertices from $`D_n`$, every remaining pair has $`a`$-colour $`n`$.

These rules give (1) by considering the last vertex of a triangle. Two more requirements govern the recursion. Both use only countable data.

### Tests for binary labels

For a countably infinite $`\alpha\lt\omega_1`$ and an integer $`i\ge0`$, a block consists of $`(i+1)^2`$ items. An item specifies $`n`$ and a matching of $`b(n)^2+1`$ pairs of vertices below $`\alpha`$. All item colours within a block are different, and **all** pairs throughout that block have disjoint vertex sets. A test is $`\alpha`$ together with a sequence $`(L_i:i\in\omega)`$, where $`L_i`$ is a list of at most $`i+1`$ such blocks at index $`i`$. There are only $`\aleph_1`$ tests by CH. Enumerate them in order type $`\omega_1`$.

At column $`\beta`$ handle all tests of index below $`\beta`$ with $`\alpha\lt\beta`$. A block is eligible if for each of its items $`n`$, every pair in the specified matching has $`c`$-colour different from $`n`$. This depends only on old columns. For each test require that for **some** $`i`$, every eligible block of $`L_i`$ has some item $`n`$ with a pair $`\{y,z\}`$ in its matching such that

```math
e(y)=e(z)=n.
\tag{6}
```

If there are no eligible blocks at the chosen index the requirement is vacuous.

Here is a useful observation for meeting a test. Suppose only finitely many colours have been processed, their classes fixed, and finitely many vertices have been assigned. Take $`i`$ so large that $`(i+1)^2`$ exceeds the sum of these two finite counts plus

```math
(i+1)(1+K),
```

where $`K`$ bounds the size of a class about to be added for **each** block. Then we can visit the eligible blocks of $`L_i`$ successively. In each, choose an unprocessed item colour with all its matching vertices still unassigned. Each processed colour and each assigned vertex excludes at most one item of this block. We will use $`K=2`$ in the simple case and $`K=T+2`$ when dealing with $`T`$ choices of a front.

### Requests for witnesses

For $`\delta\lt\omega_1`$ identify $`S_\delta`$ with the conditions of $`S`$ supported in $`\delta`$. A request consists of $`\delta`$, a condition $`p\in S_\delta`$, and countable sets of conditions in $`S_\delta`$

```math
P_n,\quad P_{w,n}\qquad(n\in\omega,\ w\lt\delta).
```

Empty sets are allowed. Since $`|S|\le(\aleph_1)^{\aleph_0}=\aleph_1`$ under CH, there are at most $`\aleph_1`$ requests. Schedule each at unboundedly many columns $`\beta>\delta`$, at most one per column, by listing all requests with $`\aleph_1`$ repetitions each and assigning unused later ordinals.

At a scheduled column seek a total $`e:\beta\to\omega`$ satisfying the two rules and all required tests, and a condition $`q\le p`$ in $`S_\delta`$ such that, for every $`n`$,

```math
P_n\ \cup\ \bigcup\{P_{w,n}:w\lt\delta,\ e(w)=n\}
\quad\text{is predense below }q\text{ in }S_\delta .
\tag{7}
```

Here predense means every strengthening of $`q`$ is compatible with a member of the indicated set. If a pair exists choose one and use its column. The requirement will later be applied with $`P_n`$ certifying that $`d^{-1}(n)`$ is bounded and $`P_{w,n}`$ certifying that $`d(w)=n`$.

If no pair exists, or there is no request, simply meet the tests and the two rules. Interleave the countably many tests and the tasks of assigning each vertex. For a test use the observation with $`K=2`$, assigning one whole eligible pair for each selected item to its colour. Give an unassigned vertex a fresh colour when its turn comes. Freeze each class immediately. This works because its size is at most two and every selected pair avoids the old colour. Thus the recursion is defined everywhere.

## Excluding new binary labellings

Work in the $`S_{\omega_2}`$-extension. Suppose there is an uncountable labelled $`X`$ as in the negation of (3). Labels must be distinct. Discard the vertices in every basic cylinder containing only countably many of the labels, losing only countably many vertices in total. Infinitely many coordinates vary among the remaining labels, since otherwise there would be only finitely many labels. For each varying coordinate each bit occurs uncountably often, by taking a cylinder on that side meeting the remainder.

For each $`i`$ make a block using distinct varying coordinates as item colours. For an item $`n`$, choose the prescribed number of disjoint pairs from $`X`$ having different $`n`$-th bits and $`c`$-colour different from $`n`$. This is possible after any finite exclusions. Choose $`b(n)+1`$ candidates on each side. The largest of the candidates has at most $`b(n)`$ earlier neighbours of colour $`n`$, so some cross pair works. Repeating and avoiding used vertices makes the block eligible.

All the blocks together are contained in a countable ground ordinal $`\alpha`$. For each $`i`$ the possible blocks there are countable and can be coded by natural numbers in the ground model. By the finite-list property above the sequence of actual blocks is captured by a ground test on $`\alpha`$. Explicitly, one may work below a condition deciding $`\alpha`$ and strengthen to obtain lists of codes of size at most $`i+1`$, discarding invalid codes. Such strengthenings are dense below a condition forcing the alleged counterexample. Eligibility of the actual block is absolute because the data and $`c`$ are ground objects.

Choose $`\beta\in X`$ above $`\alpha`$ and the index of the test. In the list selected at this column, the actual block is eligible. By (6) two of its vertices require the bit of $`\beta`$ at their item colour to differ from both bits, a contradiction. This proves (3).

## Ruling out a new extension

Suppose some condition of $`S`$ forces that $`d:\omega_1\to\omega`$ avoids all collisions. We suppress name dots. In an $`S`$-extension let

```math
R=\{n:d^{-1}(n)\text{ is unbounded in }\omega_1\},\qquad
N_n(y)=\{x\ne y:c(x,y)=n\},
```

and for each $`y`$ put

```math
B_y=\{n\in R:d^{-1}(n)\setminus N_n(y)\text{ is bounded in }\omega_1\}.
```

At most three vertices $`y`$ have $`B_y\in U^*`$. If there were four, take a colour in the intersection of these four sets avoiding all six $`a`$-values between those vertices. Such a colour $`n`$ exists by freeness. A sufficiently large $`x\in d^{-1}(n)`$ would have all four in its earlier colour-$`n`$ class. Even after deleting two, this leaves a pair whose $`a`$-value must be $`n`$, impossible.

Strengthen to a condition $`p`$ deciding this finite exceptional set $`E`$, the values of $`d`$ there, and a bound $`\xi\lt\omega_1`$ such that $`d(\gamma)\in R`$ for all $`\gamma\ge\xi`$. The bound exists because only countably many bounded preimages are involved.

Choose a countable elementary submodel $`M`$ of a sufficiently large $`H_\theta`$ containing these names, the parameters $`p,\xi,E,U,S,c,a,b`$ and the relevant forcing relations. Write $`\delta=M\cap\omega_1`$. Every condition in $`S\cap M`$ is supported in $`\delta`$ since its support is countable. In particular $`p\in S_\delta`$, $`E\subseteq\delta`$ and $`\xi\lt\delta`$. Form a request by taking

```math
P_n=\{u\in S\cap M:u\Vdash n\notin R\},\qquad
P_{w,n}=\{u\in S\cap M:u\Vdash d(w)=n\}
\quad(w\lt\delta).
\tag{8}
```

Choose a scheduled $`\beta>\delta`$ for this request. If (7) was achieved, it remains predense below $`q`$ in $`S`$ by the product factorisation. Thus $`q`$ forces for every $`n\in R`$ a witness $`w\lt\delta`$ with $`d(w)=c(w,\beta)=n`$. Since $`q\le p`$ forces $`d(\beta)\in R`$, this gives a collision. It suffices, therefore, to prove that **some** pair at this stage satisfies (7) together with the column rules and tests. This is an existence argument about the already constructed colouring. It does not require that the column we exhibit was the one chosen.

### Constructing a pair for the request

We build the candidate column and a fusion below $`p`$ in the ground model. Start by assigning the members of $`E`$ their decided $`d`$-values, processing all colours so used. Each such class has at most three elements and avoids old edges of its own colour since $`p`$ forces no collisions. It satisfies the auxiliary rule by deleting at most two elements. For each processed colour $`n`$ the condition $`p`$ itself is already in a set $`P_{w,n}`$ for an assigned $`w\in E`$.

At each finite stage the current condition $`u`$ belongs to $`M`$, while the partial assignment on $`\beta`$ is external to $`M`$. Only finitely many colours are processed and only finitely many vertices are assigned at that point. All classes are frozen as soon as their colour is processed. We now describe one step with the fronts held fixed, writing $`T`$ for the number of choices $`t`$ and assuming

```math
b(n)\ge T+2 \quad\text{for every unprocessed }n.
\tag{9}
```

The finite coordinate set is a subset of $`\delta`$, hence belongs to $`M`$. We can work in the auxiliary product $`Q`$ for these fronts. Let $`d_t,R_t,B_y^t`$ denote the interpretations obtained by projection to choice $`t`$. There are three tasks.

1. **A specified unprocessed colour $`n`$.** No extra vertices are to be put in this class. For each $`t`$ with $`n\in R_t`$ we have the unbounded set $`d_t^{-1}(n)`$.
2. **An unassigned vertex $`y\lt\beta`$.** We want to put $`y`$ in a new class. If $`y\lt\delta`$, it is outside $`E`$. For each $`t`$ the complement of $`B_y^t`$ includes a member of the ground $`U`$, by preservation in that projection. The intersection of finitely many such ground members is infinite, so in the $`Q`$-extension we can choose an unprocessed $`n`$ with $`n\notin B_y^t`$ for all $`t`$. For each $`t`$ with $`n\in R_t`$ there are then unboundedly many vertices of $`d_t`$-value $`n`$ outside $`N_n(y)`$. If $`y\ge\delta`$, choose any unprocessed $`n`$ in advance. In this case we will exclude the finite set $`N_n(y)\cap\delta`$ from the witness search.
3. **An item in an eligible block.** Take an unprocessed item colour $`n`$ with the whole matching still unassigned, as in the observation following (6). We will put both vertices of one of its pairs in this class. For each $`t`$ with $`n\in R_t`$, discard a pair if almost all of $`d_t^{-1}(n)`$, modulo a bounded set, sees at least one of its endpoints below $`\delta`$ in colour $`n`$. Use this joint test because two unbounded sets of possible witnesses, one for each endpoint, could be disjoint. More precisely, discard the pair if

```math
d_t^{-1}(n)\setminus\bigcup\{N_n(y): y\text{ is an endpoint of this pair below }\delta\}
\quad\text{is bounded}.
\tag{10}
```

At most $`b(n)`$ pairs are discarded for any one $`t`$. Otherwise a sufficiently large $`x\in d_t^{-1}(n)`$ would see a member of every one of $`b(n)+1`$ disjoint pairs below it in colour $`n`$. This contradicts the column bound. Across all choices at most $`T b(n)`$ pairs are discarded. Since $`T b(n)\lt b(n)^2+1`$, choose a surviving pair. For endpoints at least $`\delta`$ we again exclude their finitely many colour-$`n`$ neighbours below $`\delta`$.

In all three tasks, for each $`t`$ with $`n\in R_t`$ the possible witnesses form an unbounded set in the $`Q`$-extension. Remove the finite set of previously assigned vertices below $`\delta`$, the extra vertices below $`\delta`$ for this task, and the finite exclusions just described for vertices at least $`\delta`$. Apply (5) in this extension to obtain distinct witnesses $`w_t`$, pairwise of $`a`$-colour $`n`$ and pairwise avoiding $`c`$-colour $`n`$. They also avoid old $`c`$-edges of colour $`n`$ to the selected extra vertices below $`\delta`$. For each $`t`$ we now have either $`n\notin R_t`$ or a witness with $`d_t(w_t)=n`$. Strengthen in $`Q`$ to decide the finite choices, including which alternative holds for each $`t`$. On reuniting the cones, the corresponding $`v_t`$ force their respective decisions.

### Why the finite choices can be made inside the model

The preceding use of unboundedness initially gives no upper bound on the $`w_t`$. We need them all below $`\delta`$. Apply elementarity to the **finite conclusion** of the step. It asserts existence of a front-preserving $`v\le u`$, a fresh $`n`$ if not already specified, a pair index in task 3 if needed, a subset of the finite choices designated to have witnesses, and ordinals $`w_t\lt\omega_1`$ for them. It asserts the individual forcing decisions for $`v_t`$, the finite avoidances and (5). All these are statements with parameters in $`M`$, as detailed below.

* The conditions, fronts, finite set of processed colours, old $`c`$ and $`a`$, names and forcing relations belong to $`M`$. The finitely many already assigned vertices below $`\delta`$ form an element of $`M`$.
* For an extra vertex below $`\delta`$ we use the vertex itself. For one at least $`\delta`$ we need only the finite set of its earlier colour-$`n`$ neighbours below $`\delta`$. In these cases $`n`$ was fixed before the search. This finite set belongs to $`M`$ even if the vertex does not.
* For a matching use a finite indexed list giving this information for each of the two endpoints of each pair, marking which entries are finite exclusion sets. No outside ordinal occurs in the list. The fact that the two endpoints of a selected pair avoid an edge of colour $`n`$ was checked by eligibility and needs no reflection. Likewise the freshness of these endpoints was checked before the search.

In particular the finite conclusion does not mention $`\delta`$ as a bound or the external $`\beta`$. By elementarity it has a solution in $`M`$. Thus the $`w_t`$ are now below $`\delta`$ and the conditions $`v_t`$ are in $`S\cap M`$. The finite exclusions suffice for **all** extra vertices, including the outside ones. The condition $`v`$ becomes the new current condition.

Take as the entire colour-$`n`$ class the witnesses and the zero, one or two extra vertices. Its size is at most $`T+2`$, it contains no old colour-$`n`$ edge, and deleting the extra vertices leaves an $`a`$-clique of colour $`n`$. Mark $`n`$ processed even if its class is empty. The finite antichain $`(v_t)_t`$ is predense below $`v`$ and each of its members belongs to the union in (7) by (8). This predensity persists under every further strengthening.

### Fusion and conclusion

Enumerate the vertices of $`\beta`$, the required tests and the natural numbers externally in a single countable schedule. At stage $`j`$ use the first $`j`$ coordinates of a fixed enumeration of $`\delta`$ and depth $`j`$. Thus $`T_j=2^{j^2}`$. Property (9) holds initially since $`T_0=1`$. Handle the scheduled task, skipping any vertex or colour already handled. For a test take one sufficiently large $`i`$ by the observation after (6), then process its eligible blocks successively by task 3, preserving the same fronts. This is only finitely many refinements and their class sizes are bounded by $`K=T_j+2`$. Finally process by task 1 every remaining colour with $`b(n)\lt T_{j+1}+2`$. There are only finitely many because $`b(n)\to\infty`$, and they all satisfy the current bound (9). The next stage can therefore start.

All finite-stage conditions are in $`M`$, so the chosen fronts eventually cover their supports. The fusion $`q`$ belongs to $`S_\delta`$ and strengthens $`p`$. Every vertex is assigned, every required test is met, and every colour was processed with a certificate for (7). Each certificate uses conditions supported in $`\delta`$, so predensity below $`q`$ also holds in $`S_\delta`$. This gives the desired pair. It contradicts the existence of a collision-free name as shown following (8), proving (2) and the theorem.
