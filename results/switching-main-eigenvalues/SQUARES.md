# Simultaneous switching on trees for eigenvalues with rational square

**Theorem.** In every finite tree other than $K_2$, one choice of vertex signs makes **all** adjacency eigenvalues with rational square main simultaneously. In particular the switching conjecture holds for every tree whose eigenvalues all have integral squares, including all integral trees. No diameter bound is needed.

The other eigenvalues can be arbitrary. This is a partial answer to [Akbari, Kumar, Mohar and Pragada, Problem 1.6](https://arxiv.org/pdf/2609.27046#page=5) and [issue #306](https://github.com/1337isnot1337/solved-conjectures/issues/306). A [second criterion](#a-consequence-for-the-other-eigenvalues) below sometimes covers the remaining eigenvalues as well.

## Groups and a support bound

Write $A$ for the adjacency matrix. Switching by a sign vector $s$ conjugates $A$ by $`\mathrm{diag}(s)`$. Thus the condition at $\lambda$ is that $s$ has nonzero projection onto its eigenspace. Use the [rational grouping argument](https://github.com/1337isnot1337/solved-conjectures/blob/c4de2be0cd812830d22ab6d7217967eeafef4d06/research/switching-main-eigenvalues/README.md#2-rational-spectral-grouping) for the distinct monic irreducible factors $f$ of the characteristic polynomial over $`\mathbb Q`$. For rational $s$, the eigenvalues hit by $s$ are the roots of its minimal annihilating polynomial under $A$, which is rational by linear elimination. Hence the roots of each $f$ are hit all together or missed all together. Call this one condition with space $`W_f=\ker f(A)`$ over the reals. Its support $S_f$ consists of all vertices where some member of this space is nonzero.

Suppose a collection of conditions cannot all be met. Choose an inclusion-minimal such family of size $m$. Then

```math
 |S_f|\le 2m-2 \qquad\text{for every member } f. \tag{1}
```

Here is a Fourier proof of the support estimate for essential covers of the cube, following the principle of [Linial and Radhakrishnan](https://cris.huji.ac.il/en/publications/essential-covers-of-the-cube-by-hyperplanes/). For a fixed $f$ there is a signing meeting every other condition. Choose one vector from each of those other spaces with nonzero inner product against that signing. The product $h$ of the resulting linear forms is a nonzero function on the cube, of multilinear degree at most $m-1$. Wherever $h$ is nonzero the signing must miss $f$. Flipping any one sign in $S_f$ then hits $f$ and makes $h$ vanish.

For $`v\in S_f`$, the inner product of $h$ with its flip in coordinate $v$ is therefore zero. In the orthonormal basis of squarefree sign monomials under uniform measure, a flip negates precisely the monomials using $v$. Thus exactly half the squared Fourier mass uses $v$. Counting uses over $S_f$ and bounding the degree gives (1). This argument applies to any rational symmetric matrix.

## The largest square

A rational square of an adjacency eigenvalue is a nonnegative integer by algebraic integrality. For a positive integer $b$, the two signs of $`\sqrt b`$ give one condition if $b$ is nonsquare and two if it is square. A tree is bipartite, so these eigenvalues occur in pairs. The sum of the squares of the **positive** eigenvalues with multiplicity is the number of edges, by the trace of $A^2$.

The one-vertex case is immediate. We verify orders three through twelve [below](#finite-checks). Suppose a minimal family obstructs the theorem on a tree of order $`n\ge13`$. Let $a$ be the largest square in it, and $`k=\lfloor\sqrt a\rfloor`$. One condition cannot cover the cube on its own, so $`a\ge1`$. Counting conditions gives

```math
 m\le 1+a+k,\qquad |S_f|\le 2m-2\le 2a+2k. \tag{2}
```

In fact $`n\gt 2m-2`$. Otherwise $`m\ge8`$, so some $`b\ge5`$ occurs, since the squares $0,1,2,3,4$ allow at most seven conditions. Let $c_b$ count the selected conditions at each occurring positive square $b$. Then $`b-2c_b`$ is at least $-3$ for $b=1$, nonnegative for $`2\le b\le4`$, and at least $3$ for $`b\ge5`$ (the next perfect square is nine). Thus the sum of the distinct occurring positive squares is at least $2(m-1)$. But the tree has at most $2m-3$ edges. This contradicts the trace identity.

Consider an eigenvector at a selected nonzero eigenvalue of square $b$. Its support is proper. Each component induced on its nonzero coordinates has that eigenvalue, by restriction, and hence at least $b$ edges. There are at least two components. Indeed an adjacent zero vertex must see at least two nonzero neighbors by the eigenvector equation, and they are in different components since the graph is a tree.

Fix a selected eigenvalue of square $a$ and one nonzero eigenvector. Three components would need $`3(a+1)\gt 2a+2k`$ vertices. Thus there are exactly two components $C,D$ and a single outside neighbor $z$ of their union. This vertex is adjacent to exactly one vertex in each component. Any second such vertex or second edge into one component would form a cycle. No other edges leave the two components.

## Shape of the smaller component

Take $C$ smaller or tied. It has $a+d$ edges, with $`0\le d\le k-1`$ by (2). We claim that $C$ is a star with $a$ leaves, with one possible exception. If the exception occurs then $a=4$ and both $C,D$ are the tree consisting of two adjacent centers each with two leaves.

Write $e=a+d$ and $\Delta$ for the maximum degree of $C$. Its spectral radius is $`\sqrt a`$ since $`e\lt 2a`$ and the positive squares sum to $e$. A vertex of degree $\Delta$ gives a star subgraph, so $`\Delta\le a`$, with equality only if $C$ is the star by strict spectral monotonicity in a connected graph. If $d=0$, the star also follows from rank two. Indeed the bipartite incidence block has rank one, so the connected tree is complete bipartite.

For a nonstar with $`d\ge1`$, write $`\delta=a-\Delta\ge1`$. Counting closed walks of length four gives

```math
 \Delta(e-1)\ \ge\ \sum_v \deg(v)(\deg(v)-1)
   =\sum_{\theta\gt 0}\theta^4-e\ \ge\ a^2-a-d,
```

where the sum uses the positive eigenvalues of $C$ with multiplicities. The first bound uses $`\sum_v(\deg(v)-1)=e-1`$. For the equality, a closed four-step walk traverses one edge back and forth twice or uses a path of two edges. Thus $`\delta\le d`$, since $`a^2-a-d-(a-d)(e-1)=d(d-2)`$ and the possible shortfall for $d=1$ is less than $e-1$.

Remove a vertex of degree $\Delta$ and write $B_j$ for the adjacency matrices of the resulting branches, $e_j$ for their edge counts and $v_j$ for their attachment vertices. Then $`\sum e_j=d+\delta\le 2d\lt a`$. The eigenvector equation at the removed vertex and the resolvents of the branches give

```math
\begin{aligned}
 a &= \sum_j \sqrt a\, [(\sqrt a I-B_j)^{-1}]_{v_jv_j}
\\    &\le \Delta+\sum_j\frac{e_j}{a-e_j}
    \le \Delta+\frac{d+\delta}{a-d-\delta}.
\end{aligned}
```

Indeed the vector on branch $j$ is the entry at the removed vertex times column $v_j$ of the inverse. In the diagonal geometric series the odd walks vanish and the even term of order $2r$ is at most $`(e_j/a)^r`$, by the branch trace bound. Rearranging gives

```math
 a\le d+\delta+1+d/\delta\le 2d+2\le 2\sqrt a,
```

using $`1\le\delta\le d`$. Thus $a=4$, $d=1$. Both components now have five edges. In each, the remaining positive square is one, so the degree sum in the fourth-moment identity is $16+1-5=12$. With maximum degree three this saturates $`\Delta(e-1)`$. Every degree is one or three, giving the asserted shape.

## Varying a pendant star

First suppose $C$ is the star. By minimality fix signs missing the selected condition at square $a$ and meeting all the others. We will vary signs on $C$ and at $z$ only, looking to meet the entire family.

For a selected nonzero eigenvalue $\mu$ write $b=\mu^2$. On the star, the eigenvector entries are determined by the central entry. In fact, if it vanishes then so do the entries on the ordinary leaves, then on the possible leaf attached to $z$, and at $z$ itself. In that case the vector's inner product is unchanged. Otherwise normalize the central entry to one. Ordinary leaves have entry $1/\mu$.

Write $x$ for the central sign, $q$ for the sign at $z$ and $y$ for the sum of signs at the $t$ ordinary leaves. If a leaf attaches to $z$, denote its sign by $w$. The contribution from $C$ and $z$ to the inner product, multiplied by $\mu$, is

```math
\begin{aligned}
 \text{center attachment}\quad &t=a, & L_\mu&=\mu x+y+(b-a)q,
\\ \text{leaf attachment}\quad &t=a-1, & L_\mu&=\mu(x+(b-a)q)+y+(b-a+1)w .
\end{aligned} \tag{3}
```

Indeed in the first case the entry at $z$ is $`(b-a)/\mu`$. In the second case the exceptional leaf has entry $`(b-a+1)/\mu`$ and $z$ has entry $b-a$.

Thus each condition that can be affected forbids at most a single level set of its displayed form. It is enough to avoid the value that makes **one** such vector's inner product zero. For a nonsquare $b$, use only the positive square root by rational grouping. The bipartite sign change between the two eigenspaces preserves supports. A condition with zero restriction throughout these vertices is already met, since the initially missed condition has a nonzero restriction.

One exclusion will shorten the finite check. With central attachment and $`2\le a\le5`$, no selected condition of square $b=a-1$ can be affected. Otherwise its vector is nonzero throughout the star and at $z$. Its component strictly contains the star and therefore has spectral radius greater than $`\sqrt a`$. It also has $`\sqrt b`$ as a positive eigenvalue, so it has at least $a+b+1$ edges. A second component needs at least $b$ edges. This gives at least $`a+2b+3=3a+1\gt 2a+2k`$ support vertices, contradicting (2).

### At least three leaves

Take $`a\ge3`$. Use both signs among the ordinary leaves, so that the difference of two corresponding coordinate vectors certifies zero whenever needed. We may use all values

```math
 y=2-t,4-t,\ldots,t-2.
```

For $`a\ge17`$, fix $q$ and also $w$ when present. There are $`2(t-1)\ge 2a-4`$ choices of $(x,y)$. Each irrational $\mu$ forbids at most one choice by (3), and each integral $\mu$ at most two. Thus at most $`(a-k)+4k=a+3k\lt 2a-4`$ choices are forbidden. The strict inequality follows from $`(\sqrt a-4)(\sqrt a+1)\gt 0`$.

For $`3\le a\le16`$, allow $q$ and the possible $w$ to vary as well. The [exact check](check_squares.py) below shows that no choice of one level set per available condition covers this grid. We may include every possible condition, subject only to the exclusion just proved. There is still a signing meeting them all.

### One or two leaves

If $a=1$, both components are edges. Give equal signs on one edge and opposite signs on the other. This hits both $1$ and $-1$ by the chosen vector and its bipartite sign change. A nonzero kernel vector cannot be supported on the two edges alone since their adjacency matrices are invertible. If zero occurs, choose the remaining signs to hit it.

If $a=2$, both components are three-vertex paths. We claim that no vector at a selected eigenvalue of square one can have nonzero central entry on $C$. With central attachment this follows from the exclusion above. Otherwise it would be nonzero at $z$, and $D$ could not have central attachment either, by the same exclusion. Thus both paths attach at a leaf. By (3) and its derivation the two attachment leaves have entry zero, while the other two vertices of each path are nonzero. The component of $z$ needs at least two vertices. This exhausts the bound of six in (2). There are exactly three support components, so at most two adjacent zero vertices. Indeed, contracting the components gives a forest in which each adjacent zero vertex sees at least two component vertices. Both allowed zero vertices are already the two attachment leaves, each of degree two. No further vertex can be attached, contrary to $`n\ge13`$.

Consequently we can just flip the central sign on $C$. This hits the missed group of square two. It leaves the others unchanged, since every zero eigenvector vanishes at the center by the equation at an ordinary leaf.

## The exceptional pair of components

Here $a=4$, and each component has two adjacent centers with two leaves each. The support bound is twelve. Each component has eigenvalues $`\pm1,\pm2`$ with eigenvectors nonzero throughout. Indeed, assigning the two central entries equal for $2$ and opposite for $1$, and dividing each by the eigenvalue on its leaves, gives the positive cases. Use the bipartite sign change for the negatives.

For each of the four eigenvalues scale the two vectors to cancel at $z$ and extend by zero. This gives an eigenvector supported exactly on $`C\cup D`$. Also every eigenvector at these eigenvalues vanishes at $z$, by taking its equations on $C$ against the corresponding component eigenvector.

Force opposite signs at one pair of ordinary sibling leaves and take independent random signs at the other ten vertices of $`C\cup D`$. This hits zero. The forced pair cancels for each of the four displayed vectors. Its remaining ten nonzero coordinates have signed sum zero with probability at most $`\binom{10}{5}/2^{10}\lt 1/4`$. Indeed, after making all coefficients positive, subsets of a fixed sum form an antichain, so Sperner's theorem applies. There are signs hitting all four.

For square three a selected eigenvector cannot be nonzero at $z$. Otherwise write $h$ for its entry there, $u$ for the nearer center of a component, $v$ for the farther center and $\mu$ for its eigenvalue. Eliminating leaves gives

```math
 v=\mu u,\qquad
 u=\mu v+\begin{cases}\mu h&\text{central attachment},\\ h&\text{leaf attachment}.\end{cases}
```

Both centers are nonzero, and for leaf attachment $u=-h/2$, so even the attachment leaf is nonzero. Both components and $z$ would be nonzero, exceeding twelve. With zero at $z$ all entries on both components vanish, since three is absent from their squared spectrum. Thus our changes do not affect that condition.

Only the group of square two remains possible. It too vanishes on the components if it vanishes at $z$. If it can see $z$, choose its sign last to avoid cancellation. The already secured zero and four integral eigenvalues persist. As in the star case, the signs off $`C\cup D\cup\{z\}`$ were fixed at a signing meeting every condition except the selected one of square four. This finishes the contradiction.

## Finite checks

Run the [standard-library checker](check_squares.py) with `python3 -I -O -B check_squares.py` from this directory. Both finite steps use exact arithmetic.

* For orders three through twelve, generate unlabelled trees by adding a leaf in every position, keeping one copy per isomorphism class. This reaches every tree by deleting a leaf in reverse. The sorted tuple of child encodings determines a rooted tree inductively. Taking the minimum over the root forgets the root. For each tree the trace bound gives $`0\le b\le n-1`$. For nonsquares check the row space of $`A^2-bI`$, and for squares check those of $`A-\mu I`$ separately. Keep just the singular matrices. A sign vector outside each row space meets every required condition by orthogonal complementation. The checker finds one by integer elimination, fixing the first sign by global symmetry.
* For the 28 grids from (3), partition by each form's values. The value $`\mu u+v`$ with integral $u,v$ and irrational $\mu$ is encoded by the pair $(u,v)$. To test covering, take any uncovered point. Some unused partition must cover it by its unique block containing that point. Try every such partition, remove the covered points and forbid reuse of that partition. Stop a branch if the sum of the largest remaining block sizes on the uncovered set is too small. The recursion exhausts every possible cover by induction on the number of unused partitions.

On December 12, 2026, all 985 trees and all 28 grids passed on homelab. A separate diagnostic found a signing for each small tree with Krylov rank modulo $1000003$ equal to the squarefree degree of its characteristic polynomial over the rationals. The proof above only uses the supplied integer and level-set checks.

## A consequence for the other eigenvalues

Start with all distinct rational factors. While there are $m$ left, discard any whose support has more than $2m-2$ vertices. If the remaining factors have roots with rational square, **one signing hits the entire original spectrum**. Indeed no discarded factor can belong to an inclusion-minimal obstruction, by (1) applied at the first discard of any of its members. Apply the theorem to the remaining conditions. This is an existence argument. It does not say that an arbitrary signing for the remaining factors hits the discarded ones.

## Scope and sources

[Akbari, França, Ghasemian, Javarsineh and de Lima](https://doi.org/10.1016/j.laa.2020.04.029) posed the switching conjecture. See also [the later formulation and asymptotic theorems](https://arxiv.org/abs/2609.27046), the [diameter-four tree result](https://github.com/Horace-Maxwell/ai4math-results/blob/main/papers/switching-diam4/note.pdf), and the [earlier research here](https://github.com/1337isnot1337/solved-conjectures/blob/c4de2be0cd812830d22ab6d7217967eeafef4d06/research/switching-main-eigenvalues/README.md). The arguments above cover arbitrary diameters under the indicated spectral restriction. The [search record](https://github.com/1337isnot1337/solved-conjectures/issues/306#issuecomment-7650859560) and later searches on integral trees, eigenvalues with integer squares and simultaneous switching gave no earlier proof of this statement. The searches have finite coverage.

This AI-assisted written proof has author checks and two finite calculations. No Lean verification or independent review is claimed. General trees, regular graphs and the unrestricted conjecture remain outside the conclusion. A [later Lean proof by wispiANt](https://github.com/wispiANt/lean-proofs/tree/afef918cc1b99b5afaacbb2136f565436ee8ea82/tree-switching-zero), published on December 21, 2026, covers all eigenvalues of every tree with at least three vertices.
