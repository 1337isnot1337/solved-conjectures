# A rational upper certificate for three edge ranks

The retained fractions in three consecutive central edge ranks of a square-free cube graph have sum at most $83/40+o(1)=2.075+o(1)$. This improves the [analytic bound](three-edge-rank-band.md) of $2.108421826\ldots+o(1)$. The threshold needed at this width is $2+o(1)$.

The certificate uses distributions of coordinate three-cubes and two extensions of a common edge. A floating linear program with separation cuts produced candidate multipliers. The [verifier](verify_three_rank_bound.py) checks the upper bound with exact rational arithmetic using the [stored coefficients](three-rank-certificate.json). It uses only the Python standard library and does not depend on the numerical solver.

## Distributions and constraints

Index the three allowed edge ranks by $0,1,2$, with rank measured by the lower endpoint weight relative to the first rank. Set all other edge indicators to zero. For a shift $r$ from $-2$ through $2$, sample a uniform coordinate three-cube with bottom weight of relative rank $r$. Its square-free pattern is in the finite list obtained by permitting precisely the local edge ranks that fall in $0,1,2$. Work along any subsequence of dimensions on which the pattern probabilities converge. Average over axis permutations. Every shift has a probability distribution of total mass one.

Use the following constraints on these limiting distributions.

- **Square marginals.** For each relative bottom weight $s=-1,0,1,2$, taking a square on the zero side of a cube at shift $s$ or the one side of a cube at shift $s-1$ gives the same law. For a fixed ambient square at this weight, the number of choices of an extra zero coordinate and the number of choices of an extra one coordinate depend only on the weight. Thus both procedures sample a uniform square. Within a square, order the two free axes and record the bottom pair followed by the corresponding opposite pair, with the first upper edge in the same direction as the second lower edge in the verifier's indexing.
- **Vertex-rooted counts.** Mark a local vertex of weight $j$ in a three-cube at shift $r$. At a fixed ambient vertex write $p,q$ for its retained fractions among its downward and upward edges. Selecting the cube around the vertex samples $j$ distinct downward axes and $3-j$ distinct upward axes, independently between the two axis groups. The marginal root vertex is uniform at relative weight $r+j$. For the limit the samples can be taken with replacement because the ambient weight is central. Hence the law of the two retained counts is a mixture of independent $`\mathop{\mathrm{Bin}}(j,p)`$ and $`\mathop{\mathrm{Bin}}(3-j,q)`$. The mixture on $(p,q)$ is the same for every choice of $(r,j)$ with the same relative root weight. A coordinate of $(p,q)$ is zero when its corresponding edge rank lies outside the band.
- **Edge-rooted quadratic constraints.** Fix the rank $\ell$ of a root edge and its retention status. A square extending it by one other axis has a flag recording, in order, the opposite parallel edge and the two connecting edges from the root's lower and upper endpoints. There are eight flag values for each of downward and upward extension. For a fixed ambient root edge let $f$ be the vector of its conditional flag probabilities in those two extension directions. The combined matrix of same-direction and mixed-direction pairs is $\mathbb E[\mathbf 1_{\mathrm{status}}ff^{\mathsf T}]$ in the limit. The two samples in the same direction can be taken with replacement up to $O(1/n)$ error. The two samples in opposite directions are independent conditional on the edge and the ambient graph. The matrix is positive semidefinite. To read its down-down, mixed, and up-up blocks, sample a three-cube whose shift is $\ell-2,\ell-1,\ell$, respectively. Mark a root edge whose other two local bits have respectively two, one, or zero ones. For each block this generates the uniform root-edge law by counting the choices of extensions. In the mixed case the pair contributes to both transposed blocks.

For shift zero, uniform edges of each of the three local ranks map to uniform ambient edges of the corresponding rank. The objective $F$ is the sum of these three retained fractions. For a mask its coefficient is the retained count in each rank divided by that rank's ambient size in $Q_3$, namely $3,6,3$.

## Checking the multipliers

Write $E$ for the discrepancy rows from the square marginals and $R$ for the discrepancy rows equating the vertex-rooted counts to their mixtures. These are zero on the limiting distributions. Let $P$ be the list of rational quadratic forms from the edge-rooted matrices, which are nonnegative. The stored signed multipliers are $y_E,y_R$. The stored quadratic weights $w$ are nonnegative. It is enough to bound

```math
F-y_E E-y_R R+wP.
```

This expression is at least $F$ on any feasible distributions. Bound its contribution from each cube shift by the maximum coefficient over the list of square-free masks, averaged over the axis permutations within each orbit. Bound each vertex mixture's contribution by the supremum of its coefficient over the allowed $(p,q)$. The total mass of each distribution is one, so the sum of those maxima bounds the expression.

For a mixture contribution, the coefficient is a linear combination of products of two binomial probability masses with total degree three. The verifier evaluates it exactly at the grid of mesh $1/384$. For a binomial mass of degree $d$, its second derivative in its parameter has absolute value at most $2d(d-1)$, by taking second differences of its Bernstein coefficients. Round each parameter independently to its two neighboring grid points with its mean unchanged. The variance of each rounding is at most $1/(4\cdot384^2)$. Taylor's theorem bounds the change in the mean of a single binomial mass by $d(d-1)/(4\cdot384^2)$. The change for the product is bounded by the sum of the two changes since the individual masses lie between zero and one. Thus the supremum over the continuous domain is bounded by the grid maximum plus the corresponding weighted absolute error. This error is included before the verifier compares the final rational sum to $83/40$.

Every asymptotic sequence of central bands has subsequences with limiting distributions of these types, by compactness of the finite cube pattern spaces and of probability mixtures on $[0,1]^2$. Therefore the bound on each limit gives the stated uniform asymptotic upper bound.

## A feasible point above the target

The constraints above also permit an objective greater than $2073/1000$. The [rational state](three-rank-feasible-state.json) assigns probabilities to the five cube distributions and to the eight vertex-rooted mixtures. Its objective is

```math
\frac{40129567707489783193}{19353600000000000000}
=2.073493701817\ldots .
```

The separate [feasibility checker](verify_three_rank_gap.py) verifies the masses, each square marginal, all vertex count identities, and every edge-rooted matrix exactly. It checks positive semidefiniteness by rational Schur complements, including the off-diagonal tests at zero pivots. The candidate came from an optimization with a positive margin on the nontrivial matrix coordinates, followed by rational correction of the probability and moment equalities.

Together the two certificates put the optimum of this relaxation between $2.073$ and $2.075$. The feasible point is a collection of local distributions. A width-three proof at $2$ must use a constraint beyond the ones checked here.

## Four-cube marginals exclude this point

The rational point has no distribution on square-free four-cubes that gives these three-cube marginals. The [four-cube checker](verify_four_cube_obstruction.py) gives two separating inequalities, for four-cube bottom shifts $-1$ and $0$. For each shift the inequality scores the eight coordinate three-faces. It gives weight $-1$ to one distinguished orbit on the side of three-cube shift zero, weight $1$ to eleven specified ranked orbits, and weight $0$ to all other orbits in the rational state's support. Each orbit outside the state's support gets weight $4$.

Every square-free four-cube has total score at least zero. A four-cube with an unsupported face already pays for all possible negative faces, because the negative orbit occurs on only one side, with at most four faces. If all its faces are supported and one has the negative orbit, permute the four axes to put that face on the last coordinate. Permute its remaining three axes to make its mask canonical. The checker enumerates the opposite facet from its support and all the allowed last-direction edges. Those edges are allowed together exactly when their slots are independent in the intersection of the two facet graphs. This exhausts the candidates that could have negative score.

In a uniform four-cube the mean score is four times the sum of the mean scores under the two three-cube marginals. The rational state has negative values

```math
-\frac{4571764884393305047}{58060800000000000000}
\quad\text{and}\quad
-\frac{85074623515629971}{1290240000000000000}
```

at shifts $-1$ and $0$, respectively. This shows that the larger marginal constraints add information. It addresses this feasible point and does not determine the optimum with all four-cube constraints.
