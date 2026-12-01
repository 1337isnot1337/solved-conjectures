# Rank-dependent selectors on a linear syndrome

Allow the selector for a cube edge to depend arbitrarily on its lower weight in addition to its direction and linear syndrome. This extends the [bit-ordered linear state obstruction](linear-state-square-obstruction.md) by permitting entirely different rules in different edge layers. In particular it rules out a possible construction of a dense finite band using rank-dependent extended Hamming syndromes.

Let $G$ be an elementary abelian $2$-group and assign increments $g_1,\ldots,g_n$ to the directions, with at most a fixed number $b$ of copies of each increment. Assume $|G|\le Cn$. Write $s(x)=\sum_i x_i g_i$. A model retains an edge of lower weight $w$ in direction $i$ according to an arbitrary selector $A_w(s(x),i)$.

**Proposition.** Fix $0<\eta<1/2$ and $\varepsilon>0$. Consider two consecutive edge ranks $w,w+1$ with $w/n\in[\eta,1-\eta]$. If the sum of their retained fractions in the model is at least $1+\varepsilon$, then destroying the model's full squares in those two ranks requires deleting a positive fraction of the edges of their ambient band. The fraction is bounded below in terms of $b,C,\eta,\varepsilon$, uniformly over $w$ and the selectors for sufficiently large $n$.

In particular every fixed central band of $q$ ranks in a square-free model has sum of rank densities at most $\lceil q/2\rceil+o(1)$. A vanishing edit fraction on the ambient whole cube still gives the whole-cube bound $1/2+o(1)$.

## Uniform states in a weight layer

First assume each nontrivial character takes each sign on at least $\nu n$ of the increments for some fixed $\nu>0$. This holds with $\nu=1/2$ for the complete list of increments in a group of size $n$.

If up to two specified bits are fixed to zero and $x$ is uniform of a prescribed central weight on the remaining bits, its syndrome is uniform on $G$ up to a relative error $O(e^{-c n})$ at every state. To see this, fix a nontrivial character and make disjoint pairs of coordinates with opposite signs under it. There are at least $\nu n-2$ pairs. Conditional on how many bits are selected from each pair and on the unpaired bits, the choices within singly occupied pairs are independent fair choices. If any such pair is present the conditional character expectation is zero. Hence the absolute character expectation is at most the probability that there is no singly occupied opposite-sign pair.

For independent bits of mean equal to the specified weight divided by the number of available bits, this probability is exponentially small. Their total weight equals the selected weight with probability $\Omega(n^{-1/2})$ by the binomial coefficient estimate, uniformly for the weights in use. Conditioning on that weight preserves an exponentially small bound. Fourier inversion and $|G|=O(n)$ prove the relative estimate. This shows why fixed weight poses no additional loss in the complete list of syndrome increments.

## A square forced by repeated acceptance

Assign an index from $1$ to $b$ to each copy of an increment. For a fixed copy index $c$, form the subset of $G^2$

```math
D_c=\{(s,h): \text{the direction }i\text{ of increment }h\text{ and index }c
       \text{ exists and }A_w(s,i)=A_{w+1}(s+h,i)=1\}.
```

The mean of $A_w(s,i)$ over uniform states and directions differs from the actual rank density by $o(1)$, by the weight-layer estimate after excluding the edge direction. The same holds for $A_{w+1}(s+g_i,i)$, using uniformity of $s+g_i$. The overlap bound and $n/|G|\ge1/C$ show that some $D_c$ has density bounded below if the two rank densities sum to at least $1+\varepsilon$. Write $D$ for this set.

By the [additive square supersaturation lemma](linear-state-square-obstruction.md#additive-squares-in-an-edge-relation), a positive proportion of triples $(s,h,\delta)\in G^3$ with $\delta\ne0$ give the four members

```math
(s,h),\quad(s,h+\delta),\quad(s+\delta,h),\quad(s+\delta,h+\delta)
```

of $D$. Use the two distinct directions of index $c$ with increments $h,h+\delta$. At a bottom vertex of state $s$ and weight $w$ with both bits zero, membership of the first two pairs retains both lower edges. For the upper edge with increment $h$, its lower state is $s+h+\delta$ and its acceptance follows from $(s+\delta,h)\in D$. For the upper edge with increment $h+\delta$, its lower state is $s+h$ and its acceptance follows from $(s+\delta,h+\delta)\in D$, using $2\delta=0$. Thus the whole square is retained.

Each triple supplies $(1+o(1))\binom{n-2}{w}/|G|$ bottom vertices by the uniformity estimate, and a physical square is counted at most twice by the order of the increments. Since $n/b\le |G|\le Cn$, this gives a positive fraction of all $\binom n2\binom{n-2}{w}$ squares at the given bottom weight. Each deleted edge meets at most $n-1$ squares and the ambient edge ranks have sizes comparable to $n\binom{n-2}{w}$ in this weight range.

## Removing the balance assumption

Start with the entire increment list and its ambient group. In the current affine subspace, if a nonconstant character on its direction space takes one sign on fewer than $\kappa n$ remaining increments, discard that minority and restrict to the other affine hyperplane. Choose a fixed integer $q$ with $Cb/2^q<1/2$ and $\kappa>0$ small enough that $q\kappa<\min(\eta/4,\varepsilon/32,1/4)$. There can be fewer than $q$ steps. Otherwise their remaining list of more than $n/2$ increments would lie in a subspace whose size times $b$ is smaller than $n/2$. The final list has both signs on at least $\kappa n$ increments for every nonconstant character of its direction space.

Let $J$ be the discarded directions and $K$ the retained directions. A face with its bits in $J$ fixed has the same model on $K$, using the direction space of the final affine subspace. Indeed, write each increment as a common representative plus a vector of the direction space, and absorb the representative times the layer weight and all fixed-bit contributions into the layer's selector. The rank adjustment in the face keeps both ranks uniformly away from the ends, since $|J|<\eta n/4$.

Restricting the original rank densities to $K$ loses at most $2|J|/n$ in their sum, because directions are uniform in either rank. For uniform rank-$`w`$ edges with direction in $K$, the induced measure on the fixed bits in $J$ is the law of their intersection with a uniform $w$-subset of the other $n-1$ bits. The laws at $w$ and $w+1$ have total variation at most $|J|/(n-1)$. In the uniform coupling that adds one extra element, the fixed bits change only when that element is in $J$. Under the rank-$`w`$ face measure, the average sum of the two conditional rank densities is therefore at least $1+\varepsilon/2$ for large $n$. A positive fraction of this measure lies on faces whose sum is at least $1+\varepsilon/4$.

Apply the balanced case in each such face. Its required deletion count is at least a fixed fraction of the number of ambient edges at the lower rank of that face. Those counts sum with exactly the rank-$`w`$ face weights, and faces on the same retained directions have disjoint edges. The combined deletion count is a positive fraction of the entire band. This proves the proposition.

For a fixed band, apply the proposition to disjoint adjacent pairs of ranks and bound any unpaired rank by one. For an edit fraction tending to zero in the whole cube, the ambient weights of the ranks are binomial with parameters $n-1,1/2$. The fraction of deletions averaged over these ranks tends to zero. On the central ranks, the weights of either neighbor under the binomial law with parameters $n-2,1/2$ are bounded by twice its original rank weight. Markov's inequality shows that all but vanishing mass of pairs under this latter law have deletion fraction below the constant from the proposition. Under the latter law the mean of the sum of two consecutive rank densities is twice the whole edge density by Pascal's identity. Letting $\varepsilon$ tend to zero gives the whole-cube bound, also allowing added edges of vanishing mass in the square-free comparison.
