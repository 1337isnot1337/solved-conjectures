# Recovering two adjacent vertices from the second split size

OpenAI Codex and Cinna Davis

For each edge of a finite tree, delete it and record the smaller component order. Suppose the largest entry $`m`$ occurs exactly once. Write $`M`$ for the other side's order and $`c`$ for the second largest entry. We assume there are at least two edges.

**Theorem.** If both endpoints of the maximizing edge have degree at least $`c`$, the ordinary chromatic symmetric function distinguishes the tree among all finite trees.

This includes a bisecting edge. Degrees and side orders can differ. The two sides need not be isomorphic, and there are no restrictions on the shapes of their branches. This is a partial answer to [Stanley's question, §2, p. 170](https://sites.math.washington.edu/~billey/classes/Hopf.algebra/bulletins/stanley.1995.pdf#page=5).

Here is the issue at the threshold. A vertex of degree $`c`$ beside the two endpoints could be the center of a star of order $`c`$. We count the stars by recovering the distribution of rooted leaf counts of the largest branches. To separate the two sides we count connected sets meeting **at least one** of the two endpoints.

## What the ordinary invariant gives

Let $`U_T`$ sum over all spanning forests of $`T`$, giving each component of order $`j`$ a factor $`x_j`$. This polynomial is determined by the ordinary chromatic symmetric function by [Stanley's power-sum expansion, Theorem 2.5](https://doi.org/10.1006/aima.1995.1020). The sign of a term depends only on the number of parts and the order of the tree. Terms with two parts give the list of smaller orders, including multiplicities.

Call the rooted sides of the maximizing edge $`A,B`$, of orders $`m,M`$, rooted at its endpoints. If the orders tie, choose either labeling. Call the components left after deleting both endpoints the branches, rooted at their attachment vertices. The largest branch order is $`c`$. Indeed, if a branch of order $`s`$ were larger than half the tree, its attachment edge would have smaller side of order $`m+M-s>m`$, since $`s\lt M`$. All branches therefore have order at most half the tree, so their attachment edges give their actual orders, and moving farther in only decreases those orders.

Write $`C_T(y,z)`$ for the sum of $`y^{|S|}z^{|\partial S|}`$ over nonempty connected vertex sets $`S`$, with edge boundary in $`T`$. Then

```math
 C_T(y,z)=\sum_{i=1}^{m+M}y^i
 \left.\frac{\partial U_T}{\partial x_i}\right|_{x_j=z(1-z)^{j-1}} .
```

Indeed, the derivative marks one connected component. Its edges are forced. The complement is a forest with one component per boundary edge. Each complementary tree contributes $`z`$ after summing over all its edge subsets. In particular the singleton terms give the degree histogram. The terms of $`y`$-degree two give the edge degree sums, since the boundary size of an edge is the sum of its endpoint degrees minus two.

For a rooted tree $`X`$ let $`S_X`$ count connected sets containing the root with boundary measured inside $`X`$. For its branches $`D`$ at the root,

```math
 S_X=y\prod_D(z+S_D).
```

Thus $`S_X(1-z,z)=1-z`$. Each $`z+S_X`$ is irreducible over $`\mathbb Q[z,y]`$ by Eisenstein at $`z`$. It is monic in $`y`$, equals $`y^{|X|}`$ modulo $`z`$, and has constant coefficient $`z`$ in $`y`$. Consequently $`S_X`$ determines $`X`$ by unique factorization and recursion, as in [Burghart's rooted invariant](https://arxiv.org/pdf/2302.08394#page=9).

## Separating the endpoints

First assume the degree condition holds in every tree under comparison. The polynomial for sets meeting at least one endpoint is

```math
 H=z(S_A+S_B)+S_A S_B=(z+S_A)(z+S_B)-z^2 .
```

A connected set has a distinct outside vertex for each boundary edge, by acyclicity. The total degree of its term is therefore the size of its closed neighborhood. A set missing both endpoints lies in one branch, so its total degree is at most $`c+1`$. One meeting either endpoint has total degree at least $`c+1`$. Hence $`C_T`$ gives all terms of $`H`$ above total degree $`c+1`$, and $`H`$ has no terms below it.

The remaining homogeneous layer is determined by $`H(1-z,z)=1-z^2`$. A homogeneous polynomial vanishing on $`y+z=1`$ vanishes identically by scaling. Now factor $`H+z^2`$ to obtain the unordered pair of rooted sides. Joining their roots reconstructs $`T`$.

It remains to transfer the degree condition to every rival.

## Counting leaves on the largest branches

For a rooted tree $`X`$, let $`P_X`$ be the forest polynomial omitting the variable for the component of the root. Write $`Q_X=P_X+U_X`$. Then $`P_X=\prod_D Q_D`$. Give $`x_j`$ weight $`j`$ and denote the weight-$`k`$ part by $`[\,\cdot\,]_k`$.

Root $`T`$ at the endpoint in $`B`$. Its omitted polynomial is

```math
 F=P_B Q_A .
```

Every component of order greater than $`m`$ contains this root. Deleting its variable from the corresponding terms of $`U_T`$ gives exactly the parts of $`F`$ through weight $`M-1`$. This also works for $`M=m`$.

For $`M>m`$ we will use the first weight of $`P_A`$. In fact the [one-largest-branch argument](https://github.com/1337isnot1337/solved-conjectures/blob/ca79c205f8d36f30a798e849684ff3db8b091f75/research/stanley-tree-isomorphism/CENTROID-LAYERS.md) recovers $`P_A`$ through weight $`\min(m-1,M-c-1)`$. For completeness let $`D_{i,j}`$ be the mixed second derivative of $`U_T`$ in $`x_i,x_j`$, allowing a repeated derivative. For $`j>c`$,

```math
 D_{M,j}=[P_A]_{m-j},\qquad
 D_{m,j}=[P_B]_{M-j}+[P_B]_{M-m}[P_A]_{m-j}.
```

Negative subscripts give zero. When the central edge is kept there can be at most one part larger than $`c`$. When it is cut the contribution is $`U_AU_B`$, and any such part in a side contains its root. This gives the formulas, in particular $`[P_B]_{M-m}=D_{m,m}/2`$. Subtraction determines $`P_B`$ through weight $`M-c-1`$. Divide $`F`$ by this series with constant term one to obtain the stated prefix of $`P_A`$.

**Leaf-count lemma.** Suppose $`c\ge2`$, $`M\ge 2c-1`$ and the root of $`A`$ has at least two children. Then the ordinary data determine the multiset of numbers of rooted leaves in the order-$`c`$ branches, among all trees satisfying these assumptions. The root condition is automatic when $`m\ge c+2`$.

To prove the lemma, let $`\ell_X`$ count vertices with no children in $`X`$. Make the substitution

```math
 \rho(x_j)=(-1)^{j-1}t^j .
```

The sum $`\rho(U_X)`$ is zero for order greater than one by cancellation over subsets of edges. For a singleton it is $`t`$. The product rule for $`P_X`$ now gives $`\rho(P_X)=\rho(Q_X)=(1+t)^{\ell_X}`$ for order greater than one, and $`\rho(Q_X)=1+t`$ for a singleton.

Differentiate before substituting. Since each branch has order at most $`c`$, its factor has derivative one in $`x_c`$ precisely at order $`c`$, and zero otherwise. The logarithmic derivative is therefore

```math
 \rho\!\left(\frac{\partial_{x_c}F}{F}\right)
  =\sum_{D:\,|D|=c}(1+t)^{-\ell_D}
    +\binom{\ell_A}{m-c}t^{m-c}(1+t)^{-\ell_A}. \qquad (1)
```

Here the sum uses branches on both sides. Indeed $`P_A`$ and $`Q_A`$ agree after substitution. For the extra derivative $`\partial_{x_c}U_A`$, mark a connected set of order $`c`$ in $`A`$. Its complement contributes zero unless every complementary component is a singleton. Each such singleton must be a leaf since it has only one neighbor in the connected set. Conversely deleting any $`m-c`$ unrooted leaves works. The root of $`A`$ has at least two children, so the unrooted leaves are precisely its rooted leaves.

The known prefix of $`F`$ gives the left side through degree $`M-1-c\ge c-2`$ in $`t`$. If $`m-c>c-2`$ the correction can be dropped at that precision. Otherwise $`M>m`$ and $`c\ge3`$, so $`[P_A]_1=\ell_A x_1`$ was recovered above. Subtract the correction in (1). The possible values of $`\ell_D`$ are $`1,\ldots,c-1`$. Multiplication by $`(1+t)^{c-1}`$ leaves a polynomial of degree at most $`c-2`$ in the basis $`1,1+t,\ldots,(1+t)^{c-2}`$. Its coefficients give the desired counts.

## Recognizing the degree condition

For $`c=1`$ both endpoints have degree at least two since $`m>c`$. For $`c=2`$ the same observation suffices. Assume $`c\ge3`$ and that the original tree satisfies the theorem. At least one of its endpoints has a branch of order $`c`$. Its side contains that branch, the endpoint and at least $`c-2`$ other vertices, so $`M\ge2c-1`$.

If $`m\ge c+2`$, apply the leaf-count lemma in every rival. The order-$`c`$ branches with $`c-1`$ rooted leaves are exactly the stars centered at their roots. Each contributes one vertex of degree $`c`$ in $`T`$. These are all vertices of degree at least $`c`$ outside the two endpoints, since every branch has order at most $`c`$ with only its root incident to an outside edge. Subtracting their count from the degree histogram at and above $`c`$ leaves exactly two vertices. Thus the condition transfers.

Suppose finally that $`m=c+1`$. If $`M\ge 2c`$, the recovered prefix of $`P_A`$ reaches weight $`m-2`$, which already determines $`A`$. Indeed,

```math
 S_A(y,z)=\left.\sum_{k=0}^{m-1}y^{m-k}[P_A]_k
                 \right|_{x_j=z(1-z)^{j-1}} .
```

Only the coefficient of $`y`$ is missing, and $`S_A(1-z,z)=1-z`$ gives it. Divide $`F`$ by the known $`Q_A`$ through weight $`M-1`$ to obtain all of $`P_B`$. This reconstructs both sides directly.

In the remaining case $`M=2c-1`$, the smaller side of the original tree cannot host an order-$`c`$ branch, since its root would then have degree two in $`T`$. The larger side has exactly one such branch since $`M-1\lt 2c`$. Its endpoint has degree exactly $`c`$, since the branch uses $`c`$ vertices. All vertices other than the endpoints have degree at most $`c`$. Hence with $`\Delta`$ the maximum degree, the central edge has endpoint degree sum $`\Delta+c`$. In every rival some edge has this sum, and both its ends must have degree at least $`c`$.

If the smaller side in a rival had just one child at the root, it would use the unique order-$`c`$ branch. The root would have degree two, and the only possible vertices of degree at least $`c`$ would be the larger endpoint and the root of that branch. They are not adjacent. This contradiction verifies the root hypothesis in every rival. Apply (1) and subtract the stars as before. The separation argument now proves the theorem in all cases.

## Scope

For example, take two vertices joined by an edge and give each $`c-1`$ arbitrary branches of orders in $`\{c-1,c\}`$, with at least one of order $`c`$, for $`c\ge4`$. Each endpoint has degree $`c`$. Both sides have order at least $`1+(c-1)^2`$. The degree of either endpoint is below the largest split size, and the largest edge degree sum is $`2c\lt M+1`$. Thus neither the [centroid degree threshold](https://github.com/1337isnot1337/solved-conjectures/blob/ca79c205f8d36f30a798e849684ff3db8b091f75/research/stanley-tree-isomorphism/CENTROID-LAYERS.md) nor the [edge degree-sum threshold](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/main/attacks_retry/does_the_symmetric_chromatic_function_distinguish_trees/output.md) explains the whole family.

OpenAI Codex derived this argument for [issue 315](https://github.com/1337isnot1337/solved-conjectures/issues/315#issuecomment-8108586161). The unrestricted question remains open in this investigation. No Lean verification or priority claim is made.

## Sources and checks

Shuhao Yan proves reconstruction for [diameter seven](https://doi.org/10.5281/zenodo.25647818) and [at least three maximizing edges](https://doi.org/10.5281/zenodo.25651282). The family above permits unbounded diameter and has just one maximizing edge. [Yan's structural reductions](https://doi.org/10.5281/zenodo.25647288) include repeated copies of a fixed rooted decoration. Here the sides can have unrelated shapes. [Ilapogu's unbalanced criteria](https://doi.org/10.5281/zenodo.25595544) do not include the general balanced part of the theorem. The [initial source check](https://github.com/1337isnot1337/solved-conjectures/issues/315#issuecomment-8107786572) and a follow-up search for central edges, second split sizes and degree criteria located the two degree arguments linked above. This search is bounded.

On 27 December 2026 a separate OpenAI Codex session reviewed the written proof at Git blob `b38b16fe1c40c2acd7e95daae1591a886f328454`. It found no gap in the neighborhood separation, the derivative and leaf corrections, or the short-side boundary case. Subsequent edits corrected a source label, formatted the math and added these notes. The review did not cover code or priority.

The [finite checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/stanley-tree-isomorphism/check_pairs.py) uses only the Python standard library. It forms all unordered pairs of rooted sides at a unique largest split through order thirteen. It enumerates forests by edge subsets and connected sets by vertex subsets, checks the extraction of the endpoint union and the leaf distribution, and tests the missing homogeneous layer by polynomial interpolation. The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/315) records the run.
