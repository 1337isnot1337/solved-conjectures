# Gluing tournament tests and a large-girth obstruction to counting them

**Partial results for Erdős 761.** Use the [distinct-edge clique tests](distinct-edge-completion.md), or any family with their colouring-survival property. Each test reads $B=\binom t2$ distinct bits belonging to original edges and interprets them, with fixed signs, as a tournament on $t$ vertices. Let $p_q$ denote the **exact** probability that a uniform tournament on $t$ vertices admits $q$ acyclic colours.

## Orienting tests component by component

Order the tests. Just before inserting a new test $T$, form the incidence graph between earlier tests and their original edge bits. Let $k_T$ count the previously used bits of $T$, and $d_T$ the number of connected components of that incidence graph which those bits meet. If
```math
2^{k_T-d_T}p_q<1\qquad\text{for every test }T,
```
then a single orientation of the original graph requires more than $q$ colours. This criterion allows arbitrarily many tests to read a common individual bit.

Inductively keep every earlier tournament non-$`q`$-dicolourable. Complementing all assigned bits in a connected component reverses each earlier tournament in that component, preserving its dichromatic number. These choices are independent between components. Therefore the fraction of all $2^B$ patterns on the new test that can be attained, by component reversals and assigning its fresh bits, is $2^{-(k_T-d_T)}$. This exceeds the bad fraction $p_q$. Choose an attainable good pattern and continue. In particular, if the incidence graph is a forest and $p_q<1$, all tests can be made good. In general $k_T-d_T$ is exactly the increase of the incidence graph's cycle rank at this step.

Conversely, if all orientations of the host admit $q$ colours and $0<p_q<1$, there is a nonempty subfamily with this property. For **each** test in it, insertion after the rest of the subfamily increases the cycle rank by at least $\log_2(1/p_q)$. Repeatedly remove any test that could be inserted after the others under the strict inequality above. If every test were removed, the reverse order would give an orientation contradicting the hypothesis. Thus large reuse at one bit is insufficient by itself to explain failure. Many independent incidence cycles must pass through each test in a remaining subfamily.

## Why the union bound fails at large girth

Assume the host has girth greater than $B$. Every test then reads directions on a forest of original edges. Fix an acyclic orientation $D_0$ of the host. Give every original vertex an independent fair bit and reverse precisely the arcs whose endpoints receive different bits. Every resulting orientation is two-dicolourable by these vertex bits, since both classes retain the restriction of $D_0$. This reversal is also called a vertex push on the chosen set. [Push equivalence of orientations](https://arxiv.org/abs/2310.07227)

On any forest of original edges, the resulting arc directions are mutually independent and fair. Indeed for each assignment of the edge differences one can choose the bit at one root per component freely, and then all remaining vertex bits are uniquely determined. Thus under this two-colourable distribution **every individual test still has exactly the uniform tournament law**.

At least one test is two-dicolourable for every outcome of the vertex bits. Consequently even the exact marginal union-bound condition $mp_2<1$ is impossible for a family of $m$ tests on such a graph. This applies regardless of the actual maximum dichromatic number of the host.

There is a stronger limit for $q\ge3$. Write $\Delta$ for the maximum degree of the host and $v$ for the maximum number of tests reading a particular original edge. Each test reads at most $2B$ vertex bits in the switching experiment, and a vertex bit is read by at most $\Delta v$ tests. By the symmetric local lemma there would be a switch with **no** two-dicolourable test if $ep_2(1+2B\Delta v)\le1$. Hence
```math
v>\frac{1/(ep_2)-1}{2B\Delta}.
```
For fixed $q\ge3$, a fixed balanced partition into $q$ sets and a fixed order on each gives $p_q\ge 2^{-t^2/(2q)-O_q(t)}$. The colouring-and-order bound gives $p_2\le 2^{-t^2/4+O(t\log t)}$. Thus when $\ln\Delta=o(t^2)$, the maximum degree $D$ in the original test dependency graph that joins tests sharing an original edge satisfies $ep_q(D+1)\to\infty$, since $D+1\ge v$. For these hosts even the symmetric local lemma with exact tournament probabilities and that overlap graph cannot certify an orientation requiring more than $q$ colours. The component criterion above and more refined treatments of dependence have different hypotheses.

## The obstruction occurs on positive instances

For arbitrarily large integers $a$ there are graphs of chromatic number $s\ge a$, maximum degree $O(a\ln a)$ and arbitrarily large prescribed girth that have an orientation requiring more than $a$ colours. Here is a direct construction. Set $d=\lceil128a\ln(4ea)\rceil$ and fix a desired girth $g$. For large $N$ divisible by $4a$, include each pair independently with probability $d/N$ and give each included edge an independent fair direction. Put $k=N/(4a)$. With probability tending to one every pair of disjoint $k$-sets has an arc in each direction. The probability of any failure is at most
```math
2(4ea)^{2k}\exp(-dk^2/(2N))=o(1).
```
The expected number of cycles shorter than $g$ is at most $\sum_{\ell=3}^{g-1}d^\ell$, a constant at fixed $a,g$. The expected number of vertices of degree greater than $2d$ is at most $Ne^{-d/3}$ by the binomial tail bound. With positive probability the arc condition holds, there are fewer than $N/4$ short cycles and fewer than $N/4$ high-degree vertices, by Markov's inequality and the union bound.

Delete the high-degree vertices and one vertex from each short cycle. More than $N/2$ vertices remain. Any acyclic class has fewer than $2k$ vertices since a topological order on $2k$ of them forbids an arc from the last $k$ to the first $k$. So $a$ classes do not suffice. Also $s\le2d+1$ by greedy colouring. Choose $g>4d+10$, or larger as desired. For the square-root-size tests this gives $g>B$ and $\ln\Delta=o(t^2)$ as $a\to\infty$. These graphs already satisfy the desired orientation conclusion with room to spare. The obstruction concerns what individual test probabilities can certify.
