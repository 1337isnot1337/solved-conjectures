# Boundary supports that force a counterexample under random gluing

Let $`H`$ be a connected graph with $`p`$ labelled half-edges. Its cap joins all half-edges to one new vertex. Assume the cap is $`\kappa`$-edge-connected, with $`p\ge\max(3,\kappa)`$ and $`\kappa\ge2`$. Multiple ports may share an owner. Let $`R`$ be the set of full **outward**, labelled, nonzero boundary tuples extending to a nowhere-zero flow of $`H`$ over an odd finite field. Each feasible tuple is counted once. In particular $`R=-R`$. For the three-flow problem $`\kappa=4`$ suffices, and for the five-flow problem take $`\kappa=2`$.

**If the three-flow support has fewer than $`2^{p/2}`$ tuples, finitely many copies of $`H`$ can be wired into a four-edge-connected graph without a three-flow.** In fact the proportion of simple, vertex-$`p`$-connected wirings of the copies with that property tends to one as the even number of copies grows. Simplicity and vertex connectivity here describe the graph whose vertices are whole copies. The resulting physical graph inherits $`\kappa`$-edge connectivity and retains all original physical degrees. It is simple when $`H`$ is simple. The same conclusion about five-flows holds with bridgelessness and with the number of distinct sign patterns after any fixed antipodal projection of the four nonzero currents onto two signs.

For five-flows there is a stronger test which keeps both magnitudes. Let $`b_j`$ count the tuples in $`R`$ having exactly $`j`$ entries in $`\{1,-1\}`$ and the other $`p-j`$ in $`\{2,-2\}`$. The test is
```math
    \max_{\substack{u,v\ge0\\u^2+v^2=1}}
          \sum_{j=0}^p b_j u^j v^{p-j}<2^{p/2}.                       \tag{RG1}
```
This maximum comes from the exact exponential rate of a count of physical boundary assignments. For example, if all supported tuples use each magnitude $`p/2`$ times, the threshold in (RG1) is $`|R|<2^p`$. The maximum is computable from the integer coefficients, including the endpoint values, by isolating real roots after substituting $`(u,v)=(1,t)/\sqrt{1+t^2}`$.

## Edge connectivity of the physical wiring

Take $`M>p`$ copies with distinguishable ports and a perfect matching of their $`pM`$ ports. A matched pair becomes one physical edge. Collapsing each copy gives a $`p`$-regular graph $`G_0`$. Suppose $`G_0`$ is simple and $`\kappa`$-vertex-connected. If a nontrivial physical cut has size at most $`\kappa-1`$, let $`t`$ count the copies split by it. Each split copy uses at least one internal cut edge, by connectedness, so $`t\le\kappa-1`$. After deleting these $`t`$ vertices from $`G_0`$, the remainder is at least $`(\kappa-t)`$-vertex-connected, hence also $`(\kappa-t)`$-edge-connected. Deleting the at most $`\kappa-1-t`$ crossing wires between intact copies leaves it connected. All intact copies are consequently on the same side.

The other side consists of a proper nonempty subset in each of the $`t`$ split copies, so $`t\ge1`$. Each subset has cut size at least $`\kappa`$ in its *own cap*, with the cap vertex outside. On joining the copies these sizes add, except that two selected endpoints joined by one wire remove two from the sum. Such wires run between distinct split copies, with at most one wire per pair by simplicity. The physical cut size is therefore at least
```math
               \kappa t-2\binom t2=t(\kappa+1-t)\ge\kappa .
```
This contradicts the supposed cut. In particular the connectivity required of the interior is only connectedness together with the stated connectivity of the cap.

For fixed $`p\ge3`$, a uniform perfect matching has simple, vertex-$`p`$-connected $`G_0`$ with probability tending to $`\exp(-(p^2-1)/4)>0`$. Indeed each labelled simple $`p`$-regular graph occurs for exactly $`(p!)^M`$ matchings. Bollobás's enumeration gives the displayed probability for simplicity, and Wormald proves that the fraction of these simple graphs which are $`p`$-vertex-connected tends to one. We take even $`M`$ throughout. [Bollobás, *A probabilistic proof of an asymptotic formula for the number of labelled regular graphs*](https://doi.org/10.1016/S0195-6698(80)80030-8). [Wormald, *The asymptotic connectivity of labelled regular graphs*](https://doi.org/10.1016/0095-8956(81)80021-4).

## Preserving cyclic edge connectivity and girth

Suppose instead that $`H`$ is connected, its cap is bridgeless, and every subset of $`H`$ which contains a cycle has at least $`r`$ edges in its capped boundary. These are properties of a connected cyclic shore of a bridgeless graph of cyclic edge connectivity at least $`r`$: the original exterior contains a cycle, and the capped boundary agrees with the original one on every subset of the shore. Assume $`2\le r\le p`$.

Choose $`G_0`$ simple, vertex-$`p`$-connected and of girth at least $`\max(r,g)`$, where $`g`$ is any fixed integer at least three. The resulting physical graph is bridgeless by the first connectivity argument with $`\kappa=2`$. Its cyclic edge connectivity is at least $`r`$. Indeed suppose a cut of size at most $`r-1`$ has a cycle on each side. It splits $`t\le r-1`$ copies. As before all intact copies are on one side, using vertex connectivity at least $`r`$ in the graph of copies. Denote by $`W`$ the opposite side, and by $`Z_i`$ its nonempty subsets in those $`t`$ copies. The inter-copy wires in $`W`$ form a subgraph of the graph induced by those $`t<r`$ macrovertices, which is a forest by the girth assumption. Consequently a cycle of $`W`$ must lie in some $`Z_i`$: a cycle using wires would project to a nonempty closed trail in that forest. Its $`Z_i`$ has capped boundary at least $`r`$, and every other $`Z_j`$ has capped boundary at least two. There are at most $`t-1`$ wires to remove from the sum of the capped boundaries, giving
```math
       |\delta(W)|\ \ge\ r+2(t-1)-2(t-1)=r .
```
This rules out the proposed cut. Moreover, if $`H`$ has girth at least $`g`$, every physical cycle inside a copy has length at least $`g`$. Every other physical cycle traverses distinct wires whose projection contains a cycle in $`G_0`$, so also has length at least $`g`$.

At fixed $`p,r,g`$ a positive limiting proportion of all pairings meet the strengthened conditions on $`G_0`$. Among simple $`p`$-regular graphs the fixed-girth condition has a positive limiting probability by Wormald's short-cycle theorem. Its intersection with vertex-$`p`$-connectivity has the same limit by his connectivity theorem. Thus all the subcritical conclusions below continue to hold after imposing these two physical constraints. [Wormald, *The asymptotic distribution of short cycles in random regular graphs*](https://doi.org/10.1016/0095-8956(81)80022-6).

## Exact contraction averaged over all pairings

Index the nonzero current symbols in opposite pairs $`+1,-1,\ldots,+d,-d`$; the indices only specify the involution. For $`z\in\mathbb C^d`$, put $`w_{+i}(z)=z_i`$, $`w_{-i}(z)=\bar z_i`$ and
```math
      F_R(z)=\sum_{x\in R}\prod_{\ell=1}^p w_{x_\ell}(z).
```
For a pairing let $`Z`$ count assignments of one supported tuple to every copy with opposite symbols on every wire. These are exactly the extendible glued boundary assignments, because after fixing them the copies extend independently. Write $`m=pM/2`$. With $`U`$ uniform on the unit sphere in $`\mathbb C^d`$, one has
```math
 \mathbb E_{\rm pairings} Z =
 \frac{(m+d-1)!}{(d-1)!(2m-1)!!}\ \mathbb E F_R(U)^M.                \tag{RG2}
```
For a given tuple assignment, the counts of each positive and corresponding negative symbol must agree. If those counts are $`m_i`$ on each sign, there are exactly $`\prod_i m_i!`$ compatible pairings, out of $`(2m-1)!!`$. The sphere moment of the corresponding monomial is zero when the signs are unbalanced, by independent phase rotations. In the balanced case it is $`(d-1)!\prod_i m_i!/(m+d-1)!`$. To verify the latter, take independent standard complex Gaussian coordinates and write their vector as its independent radius times $`U`$. The squared coordinates before normalizing are unit exponentials, with moments $`m_i!`$, and the squared radius has gamma shape $`d`$ and moment $`(m+d-1)!/(d-1)!`$. Expansion now gives (RG2).

Since $`R=-R`$, the polynomial is real on the sphere. For even $`M`$ the $`M`$th root of its moment tends to its maximum absolute value, by continuity and positive measure of every open patch. The triangle inequality bounds its absolute value by $`F_R(|z_1|,\dots,|z_d|)`$, with equality at nonnegative coordinates. The factorial prefactor is $`\binom{m+d-1}{d-1}2^m/\binom{2m}{m}`$, whose $`M`$th root tends to $`2^{-p/2}`$. Hence
```math
 \lim_{\substack{M\to\infty\\ M\ {\rm even}}}
       (\mathbb E Z)^{1/M}
    =2^{-p/2}\max_{\substack{\|u\|_2=1\\u_i\ge0}}F_R(u).              \tag{RG3}
```
When this rate is strictly below one, the probability of any extension is at most $`\mathbb E Z`$ and tends to zero exponentially. Conditioning on the simple, vertex-$`p`$-connected event leaves this conclusion intact since that event has limiting probability bounded away from zero. For $`d=1`$ the maximum is $`|R|`$. More generally any map of symbols commuting with negation projects a genuine flow to a compatible assignment of projected tuples. Compute (RG2) for the image **set**, with repeated projected tuples removed. The absence of projected assignments excludes genuine flows. For $`d=2`$ without projection (RG3) is exactly the quantity tested in (RG1).

## Different fragments in the same wiring

For finitely many connected fragments of the same arity $`p`$, choose positive rational proportions $`\alpha_i`$ summing to one and use $`M_i=\alpha_i M`$ copies of type $`i`$. Take $`M`$ along multiples for which every $`M_i`$ is even. The same sphere calculation replaces $`F_R^M`$ in (RG2) by $`\prod_i F_{R_i}^{M_i}`$. Taking the $`M`$th root of this moment gives the maximum of the continuous function $`\prod_i |F_{R_i}|^{\alpha_i}`$. Nonnegative moduli attain that maximum jointly by the triangle inequality. The exact rate is therefore
```math
     2^{-p/2}\max_{\substack{\|u\|_2=1\\u_j\ge0}}
              \prod_i F_{R_i}(u)^{\alpha_i}.                            \tag{RG6}
```
All connectivity and girth arguments apply copy by copy. A rate below one produces a counterexample on $`\sum_i M_i|V(H_i)|`$ vertices when the sets are the full supports of fragments satisfying the hypotheses.

Here is an example of the extra information in (RG6) for abstract six-port tensors over $`\mathbb F_5`$. Let $`R_A`$ consist of the 40 balanced tuples of constant magnitude. Take one scalar orbit of four such tuples for $`R_B`$. Add 16 scalar orbits having three entries of each magnitude. The ten unordered partitions of the labels into magnitude triples each carry six such orbits. Indeed when the magnitudes on the two triples are fixed, their signed unit sums $`a,b\in\{-3,-1,1,3\}`$ must satisfy $`a+2b=0`$ modulo five. For each sign of $`b`$ of either absolute value the allowable choices contribute three tuples. Thus there are 12 for an ordered partition and 24 after swapping the magnitudes. For the 16 orbits select all six on one partition and at least one on each of the other nine. Every relabelling of $`R_A`$ meets $`R_B`$ on the common pure orbit. Every relabelling of $`R_B`$ meets $`R_B`$ on the partition where all six orbits were selected, and $`R_A`$ is invariant under all permutations. Every two-copy test of these three kinds succeeds.

The two separate rates are at least $`20/8`$ and $`8.5/8`$, by evaluating at $`(1,0)`$ and $`(1/\sqrt2,1/\sqrt2)`$ respectively. Nevertheless the square of the rate for an equal mixture is the maximum on $`0\le w=uv\le1/2`$ of
```math
       20 w^3(1-3w^2)+\tfrac58(1-3w^2)^2 .
```
Here $`u^6+v^6=1-3w^2`$. On $`[0,1/4]`$ the expression is at most $`20/64+5/8`$. On $`[1/4,1/3]`$ it is at most $`40/81+(5/8)(13/16)^2`$, since $`w^3(1-3w^2)`$ increases up to $`1/\sqrt5`$. On $`[1/3,1/2]`$ it is at most $`8/(5\sqrt5)+5/18`$ using that global maximum for the first term. Each bound is strictly below one. Thus some connected wirings of the two tensor types have zero contraction, even though every pair test succeeds. A physical application of this example would require graphs realizing the indicated supports.

A positive contraction in a finite cover admits a separate explanation. In any fixed connected wiring choose one feasible trace $`x_v`$ per fragment. On an oriented wire $`e=vw`$ put $`g_e=-x_v(e)/x_w(e)`$. Replace each fragment by sheets indexed by the nonzero field scalars, joining sheet $`s`$ at $`v`$ to sheet $`s g_e`$ at $`w`$. The chosen flow scaled by $`s`$ on each sheet matches across every wire. Each connected component covers the wiring with degree equal to the order of the subgroup generated by products of $`g_e`$ along closed walks, using inverses on reverse traversals. This degree divides $`q-1`$ for a field of order $`q`$. If each fragment has just one projective trace, those scalar equations are forced in any flow on a cover formed by lifting the wiring with whole copies of the fragments. Propagating the scalars defines a map to one component of the constructed cover, so every such connected flowable cover has degree divisible by that subgroup order. The base wiring accepts a flow exactly when the subgroup is trivial in this one-projective-trace case. [Cycle products for five-flow packets](https://github.com/sashakolpakov/solved-conjectures/blob/542c01ffc72dc21647b5cc29c031dec10e9bc6ce/research/tutte-five-flow-conjecture/TENSOR-SECTIONS.md#five-replicas-give-a-finite-packet-transport-graph).

## A finite search and the implication for a smallest counterexample

There is an integer test for a safe number of copies. Let $`B_{M,p,\kappa}`$ be the number of labelled simple $`p`$-regular, $`\kappa`$-vertex-connected graphs on $`M`$ vertices, computed for example by enumerating their adjacency matrices. Compute
```math
 D_M(R)=
 \sum_{\substack{\sum_{x\in R}n_x=M
  \\\sum_{x} n_x c_{i,+}(x)=\sum_x n_x c_{i,-}(x)=m_i\ {\rm for\ all}\ i}}
 \frac{M!}{\prod_{x\in R}n_x!}\prod_{i=1}^d m_i! ,                    \tag{RG4}
```
where $`c_{i,\pm}(x)`$ count the indicated symbols in $`x`$. This sums $`Z`$ over all pairings. Every compatible assignment has a different global reversal. Thus every good pairing admitting an assignment contributes at least two. The strict integer inequality
```math
             D_M(R)<2(p!)^M B_{M,p,\kappa}                               \tag{RG5}
```
guarantees that some good pairing has none. Enumeration finds it. Searching the even integers $`M>p`$ terminates whenever (RG3) is below one. When using a binary projection of size $`s`$, it suffices to test $`s^M m!<2(p!)^M B_{M,p,\kappa}`$. For fixed $`p,\kappa`$ a single computable number of copies suffices for every $`s<2^{p/2}`$: run this last test with the largest integer strictly below that threshold. No count of internal flow multiplicities is needed.

There is a small explicit witness if the projected support consists of just one reversal pair. Use $`p+1`$ copies wired as $`K_{p+1}`$. In a fixed triangle, assign the two ports for its incident edges at each of its vertices to positions with equal projected sign in the reference tuple. Such a pair exists since $`p\ge3`$. Choose each copy's reference reversal so that this common sign is positive. A compatible assignment would then alternate the signs of the three copies around the triangle, an impossibility. The connectivity proof applies to this wiring as well.

If an admissible graph without the desired flow has globally smallest order $`n`$, and a connected shore $`H`$ is part of it, contracting the exterior to a single vertex preserves the required lower bound on the edge connectivity of the cap. A successful test (RG5) therefore proves $`n\le M|V(H)|`$, by constructing another admissible graph. In particular a shore of order strictly below $`n/M`$ must fail the test. This does not bound the order of a minimum without finding such a shore. The [arbitrary-shore size criterion](ISOPERIMETRIC-PROFILE-OF-A-MINIMUM-COUNTEREXAMPLE.md) compares shores of different orders in one graph. The [quintic realizations of all balanced reversible supports](EVERY-BALANCED-REVERSIBLE-SUPPORT-HAS-A-QUINTIC-REALIZATION.md) preserve physical degree but can put parts behind cuts of width below four. Here the cap hypothesis is what transfers the connectivity requirement to the counterexample constructed from the support.
