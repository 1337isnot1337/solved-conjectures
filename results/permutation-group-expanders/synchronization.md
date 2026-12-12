# Synchronizing many groups

The cost we need in a product of $b$ small groups is linear in $b$, with polynomial dependence allowed on the **maximum** of their logarithmic orders. A polynomial in the log of the whole product could be far too large. The groups may be correlated by an arbitrary subgroup of their product.

## The direct product step

Suppose $Q=\prod_{i=1}^b Q_i$ is a direct product, with a [good list](tools.md) of length at most $d$ for each factor. Write the lists in rows, repeating entries evenly to length $d$ so each row has bias at most $3/4$. Let $s_{ij}$ be entry $j$ of row $i$. For a known multiple $m_{ij}\ge1$ of its order set
```math
 W=1+\max_j\sum_i \log m_{ij}.
```
We can make a good list for $Q$ of length $O(dW)$.

For column $j$ use the homomorphism
```math
 \prod_i\mathbb Z/m_{ij}\mathbb Z\longrightarrow Q,
 \qquad (a_i)_i\longmapsto(s_{ij}^{a_i})_i .
```
On the domain use a constant-bias list of length $O(W)$ from the [abelian construction in this project](https://github.com/1337isnot1337/solved-conjectures/blob/ef9344d62a60928d5cc29f72eac9df64bedff650/research/jalan-moshkovitz-abelian-bias/construction.md). That result allows arbitrary binary orders in cyclic coordinates. Omit trivial factors. Amplify to bias $1/2$ by the [first operation](tools.md), and pad the column lists evenly to a common maximum length. Their bias bounds on their domains are at most $3/4$. A trivial column just supplies identities.

Here is why this tests a representation even when many coordinates are active. Take a nontrivial irreducible of $Q$ and a factor $Q_i$ acting nontrivially. Its fixed space is zero by normality. Let $P_j$ be the projection onto vectors fixed by the whole image of column $j$, and $T_j$ the projection onto vectors fixed by $s_{ij}$ acting in coordinate $i$ only. Then $P_j\le T_j$. For any unit vector $v$ the row bound gives
```math
 4\,\mathbb E_j\|(I-P_j)v\|^2
 \ge4\,\mathbb E_j\|(I-T_j)v\|^2
 \ge\mathbb E_j\|\pi(s_{ij})v-v\|^2\ge1/2.
```
In the last display $s_{ij}$ denotes the element in that single coordinate. For the column average $B_j$, the fixed subspace is pointwise fixed and the orthogonal complement has norm at most $3/4$ by restriction to the abelian domain. Hence
```math
 \left\|\mathbb E_j B_jv\right\|^2
 \le \mathbb E_j\|B_jv\|^2
 \le1-(1-9/16)/8.
```
Amplify the concatenation by a constant factor. Treat an empty product as trivial.

## Keeping exactly the independent coordinates

Let a permutation group $V$ have surjective maps $\phi_i$ to simple groups, with kernels $M_i$. To identify $V/\bigcap M_i$, start with $B=V$. Scan the maps. Discard a map when $B\subseteq M_i$. Otherwise keep it and replace $B$ by $B\cap M_i$.

The image on all kept coordinates is their entire direct product. Indeed, before a new coordinate is kept, $B$ is normal in $V$ and $\phi_i(B)$ is a nontrivial normal subgroup of the simple image, hence the entire image. It can correct the new coordinate without disturbing any earlier one. A discarded kernel contains the current $B$ and all later intersections. At the end, the kernel on the kept coordinates equals the intersection over **all** maps. This reasoning also handles dependent maps to prime cyclic groups.

Lifts of elements in a single kept coordinate can be chosen in the intersection of the other kept kernels, since that intersection surjects to the chosen coordinate. Multiplying the lifts gives representatives for the direct product step. They need only commute modulo the final kernel.

## Arbitrary subgroups of products of small permutation groups

Let $U$ be given on disjoint sets with projections $P_i$ to $b\ge1$ permutation groups. Suppose these projections jointly determine each element and $\log |P_i|\le L$ for every $i$, with $L\ge1$. We claim that a good list of length
```math
 O\big(b(1+L)^{O(1)}\big)
```
is constructible in deterministic polynomial time in the input degree and generator description.

For each **actual image** $P_i$ take a chief series $P_i=P_{i0}\triangleright P_{i1}\triangleright\cdots\triangleright1$. Each term is normal in $P_i$. Each nontrivial successive factor is a minimal normal subgroup of $P_i/P_{i,j+1}$. Pad with trivial terms to a common length $l\le L$. Put
```math
 U_j=\{g\in U:g_i\in P_{ij}\text{ for every }i\}.
```
All $U_j$ are normal in $U$. In the chief factor $F=P_{ij}/P_{i,j+1}$ the image of $U_j$ is normal in $P_i/P_{i,j+1}$, since $U$ projects onto $P_i$. Thus it is trivial or all of $F$. Omit trivial images.

To obtain simple maps separating $F$, take one simple quotient of $F$ from a composition series of $F$. Its kernel $A$ is proper and normal in $F$. Take conjugates of the quotient map under $P_i/P_{i,j+1}$ until their kernels intersect trivially. This requires only $O(1+L)$ maps. If the current intersection $B$ is nontrivial, it is proper and cannot be normal in the ambient quotient by minimality of $F$. Some generator conjugates it to a different subgroup. As that conjugate is the intersection of the correspondingly conjugated kernels, one of them fails to contain $B$ and adding it at least halves $|B|$. If $A=1$ the first map suffices.

Compose these simple maps with the projections from $U_j$. The intersection of their kernels is $U_{j+1}$. The preceding selection procedure identifies $U_j/U_{j+1}$ with a direct product of $O(b(1+L))$ simple images. For each of them use the [short word construction](tools.md#compress-an-entire-permutation-group-into-short-words) on $P_{ij}$ followed by the specified map onto the simple image. It gives a good list of polynomial length in $1+L$. A multiple of each element order is the order of its representative in $P_{ij}$, with logarithm at most $L$.

The direct product step therefore costs $b(1+L)^{O(1)}$ per layer. Combining the $l$ layers in a balanced tree has only a polynomial cost in $1+L$ since every $U_j$ is normal in $U$. If all groups are trivial return the identity. This proves the claim.

## Computational details

We use the deterministic permutation group algorithms of [Kantor and Luks, *Computing in Quotient Groups*, §§3–4, especially P1, P4(i), P9(i), P10(iii) and P11(iii)](https://pages.uoregon.edu/kantor/PAPERS/quotient.pdf#page=3). Subgroups are represented by generators and quotient elements by representatives. These algorithms apply to given permutation groups and quotients by specified normal subgroups. In particular they provide chief series and composition series including for the chief factors. All group orders, intersections of normal subgroups, and the membership and kernel tests above are of polynomial cost. No general intersection algorithm for two arbitrary permutation groups is assumed.

For clarity, if a homomorphism $\phi:V\to R$ is supplied on generators by permutations and we want conditions modulo $M\triangleleft R$, use the permutation group on disjoint sets generated by
```math
 (v,\phi(v))\quad\text{for generators }v,\qquad
 (1,m)\quad\text{for generators of }M .
```
It consists exactly of the pairs $(x,\phi(x)m)$, by normality. Fixing the second set pointwise gives the preimage of $M$ on the first set. Specifying an attainable second permutation instead gives a lift, using ordinary point-by-point transport and stabilizers. This also works on the restriction to any subgroup for which generators have been computed. In particular the selected simple maps only need to be projections followed by conjugations and quotient maps. The intersection of two normal subgroups $A,B$ in a common permutation group can equally be found by this construction with $V=A$, $\phi$ the inclusion and $M=B$.

Generator lists for intermediate permutation groups can be reduced greedily by membership tests, retaining at most the binary logarithm of the group order, since each retained element at least doubles the generated order. The number of terms, tests and maps above is polynomial in the original input size.
