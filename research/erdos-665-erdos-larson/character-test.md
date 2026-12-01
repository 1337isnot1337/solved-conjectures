# A limit on symmetric-group character tests for the bounded-intersection requirement

Matolcsi and Weiner encode the non-axis directions of an affine plane of order $n$ as $m=n(n-1)$ permutations of $n$ symbols. They use the character table of $S_n$ to restrict the conjugacy classes of pairwise differences. If an additional permutation graph meets every non-axis line at most three times, its $n$ points give the bounded intersections sought in the [Erdős–Larson reduction](README.md). We tested whether prescribing this extra graph could exclude long intervals of orders. [Character-table method](https://doi.org/10.1002/jcd.21611) · [Cameron and Wanless on permutation graphs and covering radius](https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/cw.pdf)

For **every sufficiently large integer $n$**, including Bruck–Ryser-impossible orders, there is an assignment of an actual conjugacy class $C_{ij}$ of $S_n$ to every pair of plane-line labels and one additional marked label with the following properties.

- Labels in the same parallel class have zero agreements and labels in different classes have one. The mark has one agreement on average in each class, exactly the prescribed total number of ordered agreement pairs, and at most two agreements per line for even $n$ or three for odd $n$.
- Difference signs factor as products of signs of individual labels. The conjugacy-class multiplicities are integers because the assignments are made to individual pairs.
- For **each** irreducible character $\chi$, the full indexed matrix $(\chi(C_{ij}))$ is positive semidefinite, with rank at most $\chi(1)^2$.

Those last two constraints are necessary for genuine permutations: the matrices are Gram matrices of their unitary representation matrices in the Hilbert–Schmidt inner product. The result also gives feasible aggregate class counts for the corresponding ordinary character inequalities. The same assignment is locally realizable by distinct permutations on every graph of pair constraints of treewidth at most two, as shown below. Simultaneous realization on all pairs remains open here.

## The pair assignments

Use $n-1$ classes of $n$ ordinary labels. Assign signs $\sigma_i$ to their members, with balanced classes for even $n$ and with half the classes having sign sum $1$ and half $-1$ for odd $n$. Give the mark positive sign. For a difference let $f$ count fixed points and let $t$ count two-cycles. Set $C_{ii}$ to the identity. Between distinct ordinary labels set $f=0$ inside a class and $f=1$ across classes.

Index the $m$ ordinary labels by the cyclic group of order $m$. Define a simple undirected graph on them by the steps $\pm1,\ldots,\pm\lfloor m/4\rfloor$, adding the antipodal step if $m/2$ is odd. Its adjacency matrix $T$ has degree $m/2$. Give ordinary pairs $t=T_{ij}$.

For even $n$, prescribe mark agreements $f_i=0,2$ equally often in every class. For odd $n$, in half the classes prescribe $(n-1)/2$ zeros, one one, and $(n-1)/2$ twos. In each remaining class prescribe $(n-1)/2$ zeros, two ones, $(n-5)/2$ twos, and one three. Then
```math
\sum_{i\text{ in a class}} f_i=n,\qquad
\sum_i f_i(f_i-1)=m,\qquad \sum_i(f_i-1)^2=m.
```
These totals correspond to the $n$ points of a marked permutation graph and their $n(n-1)$ ordered pairs. For the mark differences choose $t_i=1$ on any $m/2$ labels and zero elsewhere.

Realize each off-diagonal pair's triple $(f,t,\sigma_i\sigma_j)$ by a cycle type. Use $f$ fixed points and $t$ two-cycles. On the remaining $s=n-f-2t$ symbols use either one $s$-cycle or cycles of lengths three and $s-3$, choosing the option that gives the required sign. For large $n$ every off-diagonal centralizer of this form has size at most $36n$, by the cycle-type centralizer formula. Set $C_{ij}=C_{ji}$, valid since an inverse has the same type.

## Large characters and the circulant estimate

Rasala's low-degree theorem states that except for the four partitions $(n),(n-1,1),(n-2,2),(n-2,1,1)$ and their sign twists, the degrees of the irreducibles are $\gg n^3$ for large $n$. Character column orthogonality bounds the absolute value of each off-diagonal character entry by the square root of the centralizer size. Thus these high-degree matrices are positive definite by strict diagonal dominance: there are $m$ off-diagonal entries per row and $6m\sqrt n=o(n^3)$. Their full rank is at most the square of the character degree. [Rasala on the minimal character degrees](https://doi.org/10.1016/0021-8693(77)90366-0)

Write $B$ for the matrix of all-ones blocks corresponding to the parallel classes and $J$ for the full all-ones matrix. The circulant $T$ preserves the orthogonal complement of the constant vector. Its operator norm on that space is at most $m/\pi+O(1)$. Indeed each nontrivial Fourier eigenvalue is the sum of two-sided consecutive powers of a nontrivial $m$-th root, with the zero step omitted and possibly an antipodal step added. The geometric sum has absolute value at most $1/\sin(\pi/m)$, and the two adjustments cost at most two.

## The eight small characters

The trivial and sign matrices have rank one. A sign twist of any other character amounts to conjugating its Gram matrix by the diagonal matrix of the assigned signs, including the mark. It suffices to examine three further characters.

For the standard character $f-1$, the ordinary matrix is $nI-B$. The mark vector $u_i=f_i-1$ sums to zero on each class and has squared norm $m$. Thus it is in the $n$-eigenspace, and the Schur complement of the ordinary block on its image is $(n-1)-m/n=0$. The full matrix is positive semidefinite of rank $m-(n-1)=(n-1)^2$.

The two remaining character polynomials and degrees are
```math
\chi_{(n-2,2)}=\binom f2+t-f,\quad d=\frac{n(n-3)}2;
\qquad
\chi_{(n-2,1,1)}=\frac{(f-1)(f-2)}2-t,\quad d+1.
```
The first follows by subtracting the action on singletons from the action on unordered pairs. The second is the exterior square of the standard character. Their ordinary matrices are respectively $dI+B-J+T$ and $dI+B-T$. Both vanish on the constant vector. On its orthogonal complement they are bounded below by $d-m/\pi-O(1)\gg m$, because $B$ is positive semidefinite. In each case the mark vector sums to zero by its three moment counts $\sum f_i=m$, $\sum f_i(f_i-1)=m$, $\sum t_i=m/2$. Its entries are bounded by one in absolute value. Its contribution to the Schur complement is therefore $O(1)$, less than the diagonal character degree for large $n$. This proves positivity. The rank is at most $m+1$, less than the squared degrees.

## Actual permutation realizations on sparse sets of pairs

For any three distinct labels, one can realize their three assigned classes simultaneously. More strongly, fix any realization of one edge of that triangle. The number of choices for the remaining label is at least a constant times $n!/n^2$, uniformly over the edge and the labels.

Let $x,y,z$ represent the three classes. Frobenius's class product formula counts factorizations of the fixed $z$ into representatives of the first two classes as
```math
\frac{|C_x||C_y|}{n!}
\sum_{\chi}\frac{\chi(x)\chi(y)\chi(z^{-1})}{\chi(1)}.
```
The trivial and sign terms add to two. The other six small irreducibles have bounded values on these types and dimensions at least $n-1$, giving $O(1/n)$ in total. Among the large irreducibles, bound $|\chi(x)|/\chi(1)\ll\sqrt n/n^3$ and use Cauchy–Schwarz and column orthogonality to bound the sum of $|\chi(y)\chi(z)|$ by $36n$. Thus the whole character sum is $2+O(1/n)$. Each class has size at least $n!/(36n)$, proving the uniform extension count. Taking inverses changes no types. [Frobenius formula for a fixed product, Guralnick and Malle, p. 2](https://arxiv.org/pdf/1009.6183)

A graph of treewidth at most two on at least two vertices can be completed to a 2-tree on the same vertices: start with an edge and add vertices adjacent to the ends of an existing edge. Include the available assigned classes on any added edges. Realize the starting edge, then use the triangle extension at each new vertex. At most $m+1$ previously used permutations must be avoided, fewer than the number of available extensions for large $n$. The labels can thus be realized distinctly on this graph. Common left translation makes the marked permutation the identity if it is present.

I checked the low-degree character formulas and the marks' exact moment constraints for orders 20 through 30. In those orders a direct Murnaghan–Nakayama calculation also gave strict diagonal dominance for every other irreducible using its actual values on all sixteen permitted off-diagonal types. These finite calculations supplement the large-order estimates.

Thus indexed character positivity, rank, consistent signs and all these sparse joint realization tests permit large orders excluded by the plane axioms. The construction leaves joint constraints on denser sets of labels available for an obstruction.
