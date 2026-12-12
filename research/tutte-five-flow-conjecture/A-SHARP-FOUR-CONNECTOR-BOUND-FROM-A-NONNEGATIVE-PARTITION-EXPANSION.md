# A sharp four-connector bound from a nonnegative partition expansion

Join two eight-port banks by four parallel paired connectors. Write $`C(A)`$ for the number of ordinary flows on the first bank when each of its four marked wires is closed, and similarly for $`C(B)`$. Let $`Z(A,B)`$ count flows on the assembled graph. If the boundary counts of either bank admit a nonnegative linear combination of zero-sum partition indicators, then
```math
                 Z(A,B)\ \ge\ \frac{81}{256}\,C(A)C(B).                 \tag{1}
```
The other bank can have *any* pointwise nonnegative response in the real linear span of those indicators. The constant is sharp, even for graph responses. In a failed four-parallel reassembly with both ordinary closures flowable, **both** boundary responses must therefore require negative expansion coefficients. The usual inclusion–exclusion for internal edges gives membership in the real span and does not supply the stronger sign condition. [Paired-connector network and four-parallel failure conditions](REASSEMBLING-FIVE-FLOWS-THROUGH-A-NETWORK-OF-PAIRED-CONNECTORS.md#choosing-one-scalar-per-bank).

## The boundary count

Write the four ordered pairs of an eight-port word as $`(x_i,y_i)`$. Its eight entries are in $`\mathbb F_5^\times`$ and sum to zero. For a partition $`\pi`$ of the eight contacts let $`I_\pi(w)`$ be one if the entries sum to zero on every block, and zero otherwise. Partitions with singleton blocks vanish identically. When both banks have outward currents, negate the word of the other bank throughout. The connector test on a pair of resulting words $`u,w`$ is
```math
                    u_{2i}+u_{2i+1}=w_{2i}+w_{2i+1},
                    \qquad u_{2i}\ne w_{2i}
                    \qquad (0\le i\lt4).                                \tag{2}
```
The current on the middle edge is then uniquely determined and nonzero. Global negation preserves every partition response. Thus $`Z(A,B)`$ is the sum of $`A(u)B(w)`$ over (2), with the labels fixing the order of both contacts at each connector. An ordinary word has zero sum on each consecutive pair. The ordinary count $`C`$ sums over all such words, with multiplicity given by the response.

The response $`B_0`$ consisting of four independent wires is one on every ordinary word and zero elsewhere. It has $`C(B_0)=4^4`$. For each ordinary $`u`$, exactly $`3^4`$ ordinary $`w`$ pass (2); words $`u`$ outside the ordinary sector cannot contribute to this pairing. Hence $`Z(A,B_0)=3^4C(A)`$ for every $`A`$, proving sharpness. Four disjoint paths with two contacts each give this physical response.

## Finite certificate of the bound

It suffices by linearity to take $`A=I_\pi`$. Simultaneous scaling by a nonzero field element allows the words on one bank to be represented with first coordinate one. There are 3,277 such words, 64 ordinary ones. Let $`U`$ be this projective list, $`U_0`$ its ordinary subset and $`c_\pi=\sum_{u\in U_0}I_\pi(u)`$. For $`w\in U`$ let $`m_\pi(w)`$ count **all** opposite words $`u`$ with $`I_\pi(u)=1`$ passing (2), allowing every nonzero first coordinate of $`u`$. Thus $`C(I_\pi)=4c_\pi`$, $`C(B)=4\sum_{w\in U_0}B(w)`$ and $`Z(I_\pi,B)=4\sum_{w\in U}m_\pi(w)B(w)`$. The required functional is
```math
       \sum_{w\in U}
         \left(64m_\pi(w)-81c_\pi\,\mathbf{1}_{U_0}(w)\right)B(w).        \tag{3}
```

The 384 symmetries independently swap the ends of each pair and permute the four pairs. They preserve (2), including the inequality on the first end because the sums match. The 715 partitions without singletons have 23 orbits, of which 19 have positive $`c_\pi`$. For the other four (1) follows from nonnegativity. Fix a representative of an orbit and write $`G_\pi`$ for its stabilizer. Functional (3) depends only on the average $`\bar B`$ of $`B`$ under $`G_\pi`$. This average is pointwise nonnegative, and lies in the span of the orbit sums $`S=\sum_{\tau\in O}I_\tau`$ for $`G_\pi`$-orbits $`O`$ of partitions.

For each of the 19 cases the certificate gives an integer $`D>0`$ and positive weights $`t_j`$ on projective words $`w_j`$. For every corresponding orbit sum $`S`$ it verifies the exact integer identity
```math
       D\sum_{w\in U}
        \left(64m_\pi(w)-81c_\pi\,\mathbf{1}_{U_0}(w)\right)S(w)
                    =\sum_j t_j S(w_j).                               \tag{4}
```
By linearity (4) holds for $`\bar B`$; its right side is nonnegative. This proves (1). The independent integer enumeration reconstructs (2) by choosing one admissible first current at each connector and computing the second from its sum. It checks all 1,948 orbit-column identities with 1,086 positive terms. Reproduction uses only the Python standard library. [Integer verifier](verify_four_connector_partition_certificates.py). [Exact weights and state indices](four_connector_partition_certificates.json).

For example, suppose one bank is a single cycle through the four marked wires, with the opened segments supplying four independent point-to-point currents. Its ordinary count is four. The assembled graph presents the eight contacts of the other bank as the spokes of an eight-cycle. For a word $`w`$ around this rim the number of fillings is five minus the number of distinct cyclic partial sums of its entries, by choosing the first rim current and propagating it. Their weighted total is at least $`(81/64)C(B)`$, with equality for $`B=B_0`$.

## A pointwise nonnegative response outside the coefficient cone

Write the port currents as $`(x_i,-y_i)`$. An explicit formal response is
```math
       T(x,y)=\det\!\left[\mathbf{1}_{x_i=y_j}\right]_{i,j=1}^4
                        +\sum_{i=1}^4(1-\mathbf{1}_{x_i=y_i}).           \tag{5}
```
Every determinant term is a four-pair partition indicator and each remaining summand belongs to the partition span. On the ordinary sector $`T`$ is one exactly when all four $`x_i`$ are distinct. Off it, conservation precludes just one mismatch; the mismatch count is at least two and the determinant has absolute value at most one. Thus $`T`$ is strictly positive off the ordinary sector.

No nonnegative combination of partition indicators can have the ordinary support of (5). For an individual partition with a nonempty ordinary closure, make a multigraph on its blocks with one edge for each closed wire. Its nonzero currents conserve, so every nonloop edge is on a cycle. If all vertex degrees are even, orient Euler tours and put unit flow on them. The four marked values then have only one magnitude. If an odd degree occurs, delete loops and isolated vertices. Positive degrees are at least two and at most four. There must be exactly two odd vertices, both of degree three. Suppressing degree-two vertices in their component leaves three parallel edges; the alternative two loops joined by an edge would have a bridge. On the resulting three paths assign values of magnitudes $`1,1,2`$. With at most one extra edge altogether, put magnitude one on a subdivided path if present, or on a remaining loop. At least three of the four marks have the same magnitude, so their signed values cannot all be distinct. Every cap-contributing partition would therefore give a forbidden ordinary word in a nonnegative expansion of (5).

This example distinguishes the two positivity assumptions. It does not exhibit failed reassembly: its positive value at every nonordinary word gives an extension to every nonordinary word of the other bank, by (2). Resolving (1), or even positivity of $`Z`$, for two arbitrary pointwise nonnegative responses in the partition span requires an additional argument.
