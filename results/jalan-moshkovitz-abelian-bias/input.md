# Group representation and running time

The size bound concerns the cardinality of the group itself, even if its generators are redundant. The algorithm needs a way to express elements and relations. Here are the precise input models.

* **Cyclic coordinates.** The main algorithm takes a list of orders in binary. It need not be a divisibility chain. See the gcd and lcm comparators in [the construction](construction.md#splitting-the-group). For $G^n$ take $n$ copies. The bit cost is polynomial in $n\log |G|$ at fixed bias.
* **Generators and relations.** For an explicit abelian presentation $\mathbb Z^r/\Lambda$ of finite order, take the Smith normal form with its changes of basis. This gives cyclic coordinates and expressions in the given generators for all the outputs. All order-one factors can be omitted. The work apart from listing and converting outputs is polynomial in the presentation length by [Kannan and Bachem](https://doi.org/10.1137/0208040). Words can be given by binary exponents or repeated squaring.
* **Generating permutations.** Suppose $r$ commuting permutations of $b$ letters generate $G$. The conversion below takes polynomial time in $r,b$. It also works when the generators are given as elements of a known product of cyclic groups, by solving modular equations directly. These are explicit generating-set models, as in the [permutation-group literature cited by Jalan and Moshkovitz](https://arxiv.org/abs/1201.3181).

For permutation input, on each orbit choose a point $v$ and compute exponent vectors $w_x\in\mathbb Z^r$ taking $v$ to $x$ along a breadth-first search with generators and inverses. Take $w_v=0$. Generate a lattice with
```math
 w_x+e_i-w_{g_i x}
```
for all orbit points $x$ and generators $g_i$, where $e_i$ is the corresponding unit vector. Its elements fix $v$ by commutativity. Conversely, walking around a closed path and summing these vectors, with negatives for reverse edges, gives its exponent vector. Thus the lattice equals the stabilizer in $\mathbb Z^r$. Since the action is abelian, fixing $v$ is equivalent to fixing the whole orbit.

Intersect these lattices to get the full relation lattice. Explicitly, with $B_j$ the matrices of their generators, take the integer kernel of the joint system $z=B_j u_j$ for all orbits and project to $z$. Smith normal form gives generators for the kernel. For cyclic ambient coordinates take the integer kernel of the generator matrix augmented by the diagonal of ambient orders and project onto the original variables. Both constructions have polynomial input size. Compute Smith form once more to obtain the desired presentation and evaluate the output words by powering.

[Jalan and Moshkovitz, preprint Definition 2.6, Proposition 2.9 and §3.4](https://arxiv.org/pdf/2105.01149) discuss uniform bias, invariant factors and generating-set input. Their open question in §1.5 asks for a construction. Here the bound holds for every finite abelian group, with polynomial cost in the explicit input size and $1/\epsilon$. We make no claim to find hidden relations from an opaque group-operation oracle alone.
