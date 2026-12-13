# Three ways to identify a tree at its centroid

Let $`T`$ be a tree with $`n\ge3`$ vertices. For each edge take the order of the smaller side when the edge is deleted, counting the common order once in a tie. Let $`b`$ be the largest entry, $`m`$ its multiplicity and $`c`$ the second entry in this list sorted in decreasing order with repetitions. In particular $`c=b`$ when $`m\ge2`$.

**Theorem.** The ordinary chromatic symmetric function distinguishes $`T`$ from all other finite trees if **any one** of the following holds.

1. Some centroid has degree at least $`b`$. This includes the case of a centroid edge.
2. $`2b\lt n`$ and $`m\ge b-1`$. The branches of order $`b`$ can all be different.
3. $`2b\lt n`$, $`m=1`$ and $`n\ge 2b+c-1`$.

The assertions require no bound on diameter. The first uses total degree in a polynomial counting connected sets. The second varies the weight of a largest branch and uses two points of high multiplicity. The third uses second derivatives to recover the rooted sides of a single edge.

These are partial results toward [Stanley's question, printed p. 170](https://sites.math.washington.edu/~billey/classes/Hopf.algebra/bulletins/stanley.1995.pdf#page=5). The general question is open. In particular the argument leaves out trees with just one nearly balanced edge when both endpoint degrees are small and the third inequality fails.

## Two forms of the rooted information

Use the signless spanning-forest polynomial $`U_T`$. Each edge subset contributes the product of $`x_j`$ over the orders $`j`$ of its components, including isolated vertices. The power-sum expansion in [Stanley, Theorem 2.5](https://doi.org/10.1006/aima.1995.1020) gives this polynomial, since the number of edges of a spanning forest is determined by the number of parts. The terms with two parts give the entire edge list above.

Root at a centroid $`r`$. Every side away from the root has order at most $`n/2`$. Thus $`b`$ is the maximum order of a branch incident to $`r`$. When $`2b\lt n`$ the centroid is unique and all $`m`$ occurrences of $`b`$ are such branches, since a proper descent strictly decreases order. When $`2b=n`$ the endpoints of the equal split are the two centroids.

For any rooted tree $`A`$ let $`P_A`$ record the same forests as $`U_A`$ with the root component omitted. Give $`x_j`$ weight $`j`$ and let $`[P_A]_k`$ denote the part of weight $`k`$, taken as zero for negative $`k`$. Equivalently use

```math
 R_A(y)=\sum_{k=0}^{|A|-1} y^{|A|-k}[P_A]_k .
```

When $`D`$ runs over the branches at its root, rooted at their points of attachment,

```math
 R_A(y)=y\prod_D(R_D(y)+U_D).
```

If $`P_A`$ is known through weight $`|A|-2`$, we can already recover $`A`$. To see this put

```math
 x_j=z(1-z)^{j-1}, \qquad s=1-z.
```

Every nonempty tree has $`U=z`$ under this substitution, by summing independently over its edges. The specialization $`S_A(y,z)`$ of $`R_A`$ satisfies

```math
 S_A=y\prod_D(S_D+z),\qquad S_A(s,z)=s.
```

It counts connected sets containing the root by order and number of boundary edges, since deleting such a set leaves one tree per boundary edge. Only the coefficient of $`y`$ is missing, and the value at $`s`$ recovers it.

This uses the complete rooted subtree invariant of [Burghart, Definition 1 and Theorem 9](https://arxiv.org/pdf/2302.08394#page=9), with the empty option separated off. In this notation each $`S_D+z`$ is monic in $`y`$, is $`y^{|D|}`$ modulo $`z`$ and has constant term $`z`$. Eisenstein's criterion and unique factorization recover the branch polynomials and then the entire rooted tree by induction. In a tree a connected set has a different exterior vertex for each boundary edge.

## Large degree at the centroid

Let $`C_T(y,z)`$ count **all** nonempty connected sets by the same two statistics. It is determined by $`U_T`$ since

```math
 C_T(y,z)=\sum_{i=1}^n y^i
 \left.\frac{\partial U_T}{\partial x_i}\right|_{x_j=z(1-z)^{j-1}} .
```

Indeed, the derivative selects a component, which determines its internal edges. The remaining forest contributes $`z`$ for each component of the complement after summing over edge subsets there. In particular $`[y]C_T`$ gives the degree histogram.

We first recognize the degree condition in every rival. If $`2b=n`$, any vertex of degree at least $`b`$ must be a centroid. A nonendpoint of the balanced edge has all neighbors in its own half, hence degree at most $`b-1`$. If $`2b\lt n`$, a degree greater than $`b`$ can occur only at the centroid. Assume therefore that all degrees are at most $`b`$ in the single-centroid case. Here we may take $`b\ge2`$, since $`b=1`$ gives a star.

Away from the centroid, a vertex of degree $`b`$ must be the root of a whole branch of order $`b`$ with $`b-1`$ leaf children. Conversely, a noncentroid with $`b-1`$ leaf neighbors must use that entire branch, since the centroid is a nonleaf. The centroid itself cannot have $`b-1`$ leaf neighbors under the present degree bound. At most one further branch, of order at most $`b`$, would give $`n\le 2b`$. By the leading partition result of [Gonzalez, Orellana and Tomba, Theorem 4.4](https://arxiv.org/pdf/2507.15986#page=5), the multiset of leaf-neighbor counts at nonleaves is determined. Consequently the number of degree-$`b`$ vertices minus the number with $`b-1`$ leaf neighbors detects degree $`b`$ at the centroid. This uses the same observation as in the [pendant-leaf criterion](LEAF-HUB.md).

Now choose a centroid of degree at least $`b`$ in each tree. For a connected set, the sum of order and boundary size counts the set together with all its neighbors. If the set avoids the centroid, this union lies in one branch together with at most the centroid, so the sum is at most $`b+1`$. If the set contains the centroid, the union contains its closed neighborhood, so the sum is at least $`b+1`$.

Thus $`C_T`$ supplies every term of $`S_T`$ of total degree greater than $`b+1`$, and there are none of smaller degree. The remaining homogeneous part is determined by $`S_T(1-z,z)=1-z`$. Indeed a homogeneous polynomial vanishing on $`y+z=1`$ vanishes everywhere by scaling. Rooted completeness now proves the first assertion.

## Many largest branches

Suppose $`2b\lt n`$. A component larger than $`b`$ necessarily contains the centroid. Its variable can be deleted to recover every term of $`R_T`$ of $`y`$-degree greater than $`b`$. This is the [large-component extraction](REPEATED-BRANCHES.md).

Perturb just one variable, using $`x_b=z s^{b-1}+w`$ and keeping the other specializations as before. Let $`F_T(y,w)`$ be the resulting $`R_T`$ over the field $`\mathbb Q(z)`$. If the largest branches are $`A_1,\ldots,A_m`$, and $`H`$ is the rooted tree left after removing them, then

```math
 F_T(y,w)=S_H(y,z)\prod_{i=1}^m\big(w+z+S_{A_i}(y,z)\big).
```

An off-root component of order $`b`$ must be a whole such branch. Hence the rooted contributions within a branch are unperturbed and its unrooted contribution changes by $`w`$. In particular $`F_T(s,w)=s(1+w)^m`$. Restoring the root component in $`F_T`$ gives

```math
 \left.U_T\right|_{\mathrm{perturbed}}
   =z(1+w)^m+w[y^b]F_T(y,w).
```

The geometric weights on the root component give $`z F_T(s,w)/s`$, with the second term accounting for its one exceptional weight. This recovers the entire coefficient of $`y^b`$.

For two trees with equal ordinary invariants put $`D=F_T-F_{T'}`$. Its separate degrees in $`y,w`$ are at most $`b-1,m`$. It vanishes to order at least $`m+1`$ at $`(0,-z)`$, since all the displayed factors vanish there, including the prefactor. It vanishes to order at least $`m`$ at $`(s,-1)`$ by the $`m`$ branch factors.

For clarity, set $`y=sY/(1+Y)`$ and $`w=(-z-W)/(1+W)`$ and clear denominators:

```math
 E(Y,W)=(1+Y)^{b-1}(1+W)^m
 D\left(\frac{sY}{1+Y},\frac{-z-W}{1+W}\right).
```

The first order of vanishing forces every monomial of $`E`$ to have total degree at least $`m+1`$. The second forces total degree at most $`b-1`$. Indeed the reversed polynomial $`Y^{b-1}W^m E(1/Y,1/W)`$ vanishes to order at least $`m`$ at the origin. If $`m\ge b-1`$ both bounds are incompatible. The changes of variable are invertible, so $`D=0`$. Setting $`w=0`$ gives equality of the complete rooted invariants.

## One largest branch

Assume $`m=1`$ and $`2b\lt n`$. Cut off the order-$`b`$ branch $`A`$ and denote the other side by $`H`$, of order $`h=n-b`$. Root the sides at the old endpoints. Every branch at either root has order at most $`c\lt b`$. Consequently $`P_A,P_H`$ use only variables of index at most $`c`$. Put $`G_i=[P_A]_i`$ and $`F_i=[P_H]_i`$. Cutting or retaining the special edge gives

```math
 U_T=U_A U_H+\sum_{i,j} x_{n-i-j}G_iF_j .
```

Write $`D_{r,j}=\partial^2 U_T/(\partial x_r\,\partial x_j)`$. For $`j>c`$ both derivatives below kill the second term. In the first term each factor is at most linear collectively in all variables of index above $`c`$. Thus

```math
 D_{h,j}=G_{b-j},\qquad
 D_{b,j}=F_{h-j}+F_{h-b}G_{b-j},\qquad
 F_{h-b}=\tfrac12 D_{b,b}.
```

This last factor of two is necessary when the selected parts coincide. We recover $`P_H`$ through weight $`h-c-1`$ by subtraction. At the original centroid the omitted-root product is $`P_H(P_A+U_A)`$, known through weight $`h-1`$ by the large-component extraction. Divide as a series by the recovered prefix of $`P_H`$, whose constant term is one. This gives $`P_A`$ through weight $`\min(b-1,h-c-1)`$.

When $`n\ge 2b+c-1`$ this reaches $`b-2`$. The one-missing-coefficient observation recovers $`A`$. Divide the original product by the now known $`P_A+U_A`$ through weight $`h-1`$ to get all of $`P_H`$. Rejoining the two rooted sides proves the last assertion.

## Why the extra layer matters

Take a hub with a three-vertex path attached by an end and three single leaves. Compare it with a hub having a three-vertex path attached by its middle, a two-vertex branch and one leaf. These trees of order seven have $`b=3`$ and agree on every forest having a component larger than three. Yet the coefficient of $`x_2^2x_3`$ is zero for the first and one for the second. The parameters $`b=3,c=2,n=7`$ attain equality in the third criterion.

[Exact checker](check_centroid_layers.py) · [Research thread and bounded source check](https://github.com/1337isnot1337/solved-conjectures/issues/315#issuecomment-7649210750)

Run from the repository root with Python 3.

```sh
python3 docs/research-results/stanley-tree-subdivisions/check_centroid_layers.py
```

The check covers 477 rooted choices with a centroid at the root, of orders three through eleven, with 330,084 spanning forests. It compares the connected-set derivative with direct vertex subsets, checks the two degree bounds and the perturbed layer by integer evaluation over interpolation grids, and checks the second derivatives and quotient in the unique-maximum case. It includes a separate order-thirteen example at the multiplicity threshold with three different four-vertex branches. These tests are finite cross-checks. The proof is written, without Lean verification or independent review.
