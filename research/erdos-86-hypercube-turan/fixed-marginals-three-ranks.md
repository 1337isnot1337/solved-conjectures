# Larger face marginals alone cannot close the three-rank bound

For every fixed $D\ge3$, consider the [three-rank moment relaxation](three-rank-edge-moments.md) augmented by distributions of square-free ranked cube patterns through dimension $D$. Require consistency under restricting any of the cube coordinates, with the corresponding change in bottom rank. Keep the same vertex and edge moment constraints on three-cubes. **This relaxation has feasible values strictly above $2$ for every fixed $D$.**

The result concerns the larger cube marginals together with the existing moments. Additional moment constraints involving those larger faces are outside its scope.

## A first-order change of the alternating construction

Use allowed edge ranks $0,1,2$. At each face dimension at most $D$ and each relative bottom rank, start with the deterministic pattern retaining all edges of ranks $0,2$ and no others. For each individual rank-one edge of the face, give probability $t$ to the pattern obtained by adding that edge alone. The remaining probability goes to the starting pattern. For sufficiently small $t>0$, these are probability laws on square-free patterns, since any full square would require two edges of rank one. The laws are consistent under face restriction. A rank-one edge inside the smaller face still has probability $t$ of being the single added edge. All outcomes with the added edge outside the smaller face restrict to its starting pattern. Denote these laws by $X(t)$, with objective $2+t$.

Consider the edge-rooted matrices for a distinguished rank and retention status. In the status agreeing with the starting pattern, let $b$ be the vector of the two deterministic extension flags, one from each side. The conditional samples on disjoint axes use different added edges outside the root, so the matrix from $X(t)$ has the form

```math
\rho b b^{\mathsf T}+t(bv^{\mathsf T}+vb^{\mathsf T}),
```

where $\rho$ is the mass of the root status and $v$ sums the changes of the two extension distributions under the individual added edges. Indeed, the linear contribution from an added edge in one extension leaves the other extension in its starting flag. The root itself, when of rank one, is absent with mass $1-t$, giving $\rho=1-t$. The other starting statuses have $\rho=1$. For a retained root of rank one the only added edge is the root and its matrix is positive semidefinite. An omitted root of rank zero or two has mass zero.

On the allowed flag indices, let $S$ be the vector space of vectors whose sum in the downward block equals their sum in the upward block. Coordinates outside the allowed flags are zero. The two blocks of $b$ each sum to one and the blocks of $v$ each sum to zero. The displayed matrix is supported on $S$ and exceeds a negative multiple of $t^2$ times the identity there, because it equals

```math
\rho\bigl(b+(t/\rho)v\bigr)\bigl(b+(t/\rho)v\bigr)^{\mathsf T}
  -(t^2/\rho)vv^{\mathsf T}.
```

For the vertex moments, write the laws using the moments of $(p,q)$ of total degree at most three, with constant moment one. For vertex rank one, take the first-order truncation in $t$ of the deterministic law $(p,q)=(1,t)$. At vertex rank two use $(t,1)$. Use the actual deterministic starting law at other ranks. The first-order moments, denoted $m_X(t)$, give exactly the vertex count distributions of $X(t)$. This follows by expanding the independent binomial probabilities for the sampled rank-one incident directions. Each specific direction occurs alone with probability $t$ at first order. The exact deterministic moment vector $m(t)$ before truncating differs from $m_X(t)$ by $O(t^2)$.

## A strictly feasible reference from cube graphs

We construct one limiting square-free band law $Z$, as a finite mixture, with the following properties.

1. Every common-edge matrix is positive definite on its allowed space $S$.
2. The moment vector at each vertex rank is in the relative interior of the allowed moment set.

Use a fixed number of coordinate blocks of positive asymptotic proportions. Project each vertex to its vector of block parities, with a fixed affine shift of that vector. Choose a square-free template on the cube of block indices and an integer rank offset $\tau$. Retain an ambient edge in block $j$ if the following hold at its lower endpoint. The projected bit in block $j$ is zero, its projected edge belongs to the template, and its physical relative rank is the projected vertex weight plus $\tau$. Keep only edges of the three allowed physical ranks. A square using two axes in one block has two parallel edges with different initial block parities, so they cannot both be retained. A full square using distinct blocks would project to a full coordinate square in the template, since each lower projected bit would be zero on its own edge. Thus the ambient graph is square-free.

The affine shifts can be chosen to ensure that a particular block parity vector is compatible with the total parity at a prescribed root rank. At a central weight, the block parity vectors compatible with the total parity are asymptotically uniform. For any proper nonempty union of blocks, pair coordinates inside and outside that union. There are linearly many such pairs. The associated character expectation vanishes conditional on the pair occupancies if a pair is singly occupied. The probability of no such pair is exponentially small even after conditioning on central weight, by the [fixed-weight pairing argument](rank-dependent-syndromes.md#uniform-states-in-a-weight-layer). This proves uniformity in the total-parity class. The conclusion remains true after fixing a finite set of bits. Also, among the available down directions or up directions at a uniform central vertex, each block has fraction tending to its asymptotic proportion. This follows from concentration of hypergeometric block counts and remains true under parity conditioning of positive probability.

For the edge constraints, take two blocks of equal size, with the first assigned to the root direction. Fix a root rank and status and choose any allowed upward extension flag. Use a template square with root at the bottom edge in the first direction, and place the chosen flag on that square. Set the offset so that this projected root lies at the prescribed physical rank. At a root whose block parities and root direction match this placement, an upward extension from the second block gives the chosen flag. A downward extension from the second block has all three extra edges absent. Its two connecting edges start at the wrong projected bit and its opposite edge has the wrong relative rank. To obtain any allowed downward flag, put the projected root on the upper parallel edge of the square and use the corresponding rank offset. Then the upward extension from the second block gives the zero flag.

In either placement, an extension in the first block has the same flags for a fixed root status, independently of the chosen template. The opposite parallel edge starts in projected bit one. The only possible retained extra edge is a copy of the root edge in that first block. Thus the conditional flag vectors from these examples span $S$. The all-zero second-block flags supply a common base vector, and varying one chosen flag gives a multiple of its coordinate vector minus the zero-flag vector, separately in each side. Each root event has positive limiting probability. Taking a finite mixture over all these examples provides a positive quadratic form on every $S$, as the matrices average outer products of the conditional flag vectors.

For the vertex moments, let $s$ be a rank where both neighboring edge ranks are allowed. Choose any $(p,q)$ in the open triangle $p,q>0$, $p+q<1$. Use three block proportions $p,q,1-p-q$. The template consists of a path with a downward edge in the first block and an upward edge in the second at its middle vertex. Choose the offset and parity condition to place that middle vertex at rank $s$. This realizes fractions $(p,q)$ on a set of roots of positive limiting probability. At a boundary rank with only one neighboring edge rank allowed, use a single edge and a block proportion in $(0,1)$ for that direction. The achievable points contain an open set in the allowed number of parameters. Evaluations of the degree-at-most-three monomials on any such open set span their full evaluation space, since a polynomial vanishing there is zero. A finite affinely spanning set of evaluations therefore occurs with strictly positive weights in a finite mixture. Its moment vector lies in the relative interior of the allowed moment set. When both neighboring ranks are forbidden the set is a singleton. Include these vertex models in the same mixture as the edge models. All assertions survive this mixing, and all its face marginals are consistent because they come from actual limiting cube laws.

## An adjustment of order $t^2$

For a large fixed constant $C$ put $\lambda=Ct^2$ and use the cube laws $(1-\lambda)X(t)+\lambda Z$. Their consistency is exact. Choose $C$ large enough that the positive minimum eigenvalues of $Z$ on the finitely many spaces $S$ cover all the $O(t^2)$ negative parts of $X(t)$. The resulting edge matrices are positive semidefinite.

The vertex count equations require the moment vector $(1-\lambda)m_X(t)+\lambda m_Z$. It can be written as

```math
(1-\lambda)m(t)+\lambda\left(m_Z+\frac{1-\lambda}{\lambda}(m_X(t)-m(t))\right).
```

The term in parentheses stays in the allowed moment set for large enough $C$, by relative interior and the $O(t^2)$ difference. The perturbation is in the affine space of allowed moments, including the fixed constant coordinate. Therefore the required vector is a convex combination of two allowed moment vectors. Its vertex mixtures exist.

The adjusted state has objective $2+t-O(t^2)>2$ when $t$ is small enough for the chosen $D$. This proves the claim. It also explains how the particular rational state can fail four-cube marginals even though the full relaxation with those marginals still has a gap.
