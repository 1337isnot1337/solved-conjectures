# Coherent dipoles occupy a dense subgraph at every sink

Let $`G`$ be a connected simple cubic graph with no nowhere-zero five-flow. Fix a sink $`t`$. A vertex $`s\ne t`$ is **active** if there is a nonzero edge assignment modulo five with all three outward currents one at $`s`$, all three minus one at $`t`$ and conservation elsewhere. Let $`A_t`$ be the induced subgraph on these vertices.

**Path interpolation.** On any simple path of at most four edges avoiding $`t`$, if both endpoints are inactive then every interior vertex is inactive. Chords of the path are allowed. Consequently, at girth at least seven every component of $`A_t`$ has minimum degree two, and its degree-two vertices have pairwise intrinsic distance at least three.

In a hypothetical smallest counterexample each $`A_t`$ is nonempty. Writing $`n=|V(G)|`$, $`g`$ for its girth and $`r=\lfloor(g-1)/2\rfloor`$, there are at least

```math
              |A_t|\ \ge\ 2^{3r/4}
```

different sources at **each** specified sink. Each supports a common physical assignment with three equal currents at either end. The total number of rows with precisely two reciprocal vertices satisfies

```math
       \sum_{\{s,t\}}N_{RR}(s,t)
        \ \ge\ 18n\,2^{3r/4}\,4^{(n-12)/6}.
```

## The path calculation

Distinguish a simple path of length $`L\in\{2,3,4\}`$. Expose two arms at each end, one at each interior site and the three arms of $`t`$, obtaining $`L+6`$ ports. Keep any chord or edge to the sink as an isolated wire with opposite currents at its ends. The exterior count is nonnegative and belongs to the span of zero-sum partition indicators on these ports by inclusion–exclusion. An ordinary star has outward currents $`(a,a,-2a)`$, a reciprocal star has $`(a,a,2a)`$ and a coherent star has $`(a,a,a)`$, with $`a\ne0`$.

Call a conserved boundary word forbidden if it fills the entire path and sink ordinarily, or if one path endpoint and the sink are each coherent or reciprocal and all other sites fill ordinarily. The first case would give a five-flow. For the second, the [two-site identities](TWO-SITE-DIPOLE-COUNTS-RECOVER-THE-ORDINARY-FIVE-FLOW.md#two-characters-of-the-repeated-current) give $`N_{RR}=3N_{RC}=3N_{CR}=9N_{CC}`$ at every pair when the ordinary count is zero. Inactivity of both endpoints therefore forces zero exterior count in every forbidden case, including every individual prescribed boundary word.

For completeness the following integer certificate proves that the remaining words admitting an interior coherent source and coherent sink also have zero exterior count. The group $`\Gamma`$ swaps the two arms independently at each endpoint, reverses the path and permutes the three sink arms. Average the exterior over these 48 permutations. Inactivity and the existence of some interior source are invariant under these operations and under simultaneous scalar multiplication. For a partition $`\pi`$ without singleton blocks put

```math
 v_w(\pi)=\sum_{\gamma\in\Gamma}
       \prod_{B\in\pi}\mathbf{1}\!\left[\sum_{i\in B}(\gamma w)_i=0\right].
```

Let $`T`$ contain one representative of every orbit under these permutations and scalars that is not forbidden and that admits an interior coherent source and coherent sink. In the [integer certificates](inactive_path_dipole_certificates.json) the positive multiplier $`b`$ is recorded as `scale`, and the coefficients $`c_w`$ of forbidden words as `zero`. For *every* nonsingleton partition the verified identity is

```math
               b\sum_{w\in T}v_w(\pi)
                  =\sum_{w\ {\rm forbidden}} c_w v_w(\pi).
```

| Path edges | Partition orbits | Target word orbits | Forbidden words with coefficients |
| --- | ---: | ---: | ---: |
| 2 | 66 | 1 | 25 |
| 3 | 249 | 4 | 100 |
| 4 | 1,124 | 24 | 376 |

Linearity and nonnegativity give zero for every target word. The [standalone verifier](verify_inactive_dipole_paths.py) generates the target orbits by starting from the required coherent triple at a source and filling each ordinary branch. At each new ordinary site the known incoming current admits three ordered splits. The verifier checks that every listed word is forbidden by solving the divergence equations along the path, and checks the identity on each partition orbit by integer arithmetic.

## Counting sources on the native graph

The two residual cuts of a [coherent dipole](TWO-SITE-DIPOLE-COUNTS-RECOVER-THE-ORDINARY-FIVE-FLOW.md#two-separating-bonds-in-one-coherent-dipole) separate the closed neighborhoods of its two terminals. In particular every active vertex is at distance at least three from $`t`$. An active site cannot have two inactive neighbors by the two-edge interpolation. If distinct degree-two sites in the active subgraph had intrinsic distance one or two, adjoining their inactive neighbors would give a path of three or four edges with inactive ends. Those ends must be distinct, since otherwise the path closes a cycle of length at most four. Thus the closed neighborhoods of the degree-two sites in each active component are disjoint.

Write $`n_2,n_3`$ for the numbers of vertices of the two degrees in any nonempty component. Disjointness gives $`n_3\ge2n_2`$. In a nonbacktracking walk started from a uniformly random directed edge, each successive directed edge is uniform when the next step is chosen uniformly from all nonreversing options. A directed arrival is therefore at a degree-three site with probability $`3n_3/(2n_2+3n_3)\ge3/4`$. The conditional Shannon entropy in bits of the next $`r`$ steps given the initial directed edge is at least $`3r/4`$, by the chain rule. From a fixed initial edge these continuations terminate at distinct vertices since two different paths of length $`r`$ from its head to one endpoint would contain a cycle of length at most $`2r<g`$. The entropy is bounded by the logarithm of the component order, giving the asserted estimate for every nonempty component separately.

At a smallest counterexample, all sites at distance three from $`t`$ are active by the [private middle-edge count](TWO-SITE-DIPOLE-COUNTS-RECOVER-THE-ORDINARY-FIVE-FLOW.md#two-separating-bonds-in-one-coherent-dipole). Every site at distance four is active as well: its predecessor at distance three already has an inactive neighbor at distance two. The initial sites exist because the minimum graph has girth at least eleven. Removing the two terminals of an active pair leaves a connected six-port fragment by three-vertex-connectivity. The [affine count for an attained boundary](INDEPENDENT-BISECTION-SIGNS-AT-A-PRIVATE-ZERO.md#counting-all-lifts-of-an-attained-boundary), with $`n-2`$ ordinary sites and six ports, gives at least $`4^{(n-12)/6}`$ assignments for the specified coherent word. The four scalars, the factor nine from $`N_{RR}=9N_{CC}`$, and counting each unordered pair twice give the claimed total.

The bound on the path length is the outstanding restriction in this approach. If the same interpolation held on arbitrary simple paths avoiding $`t`$, each active component could have at most one external neighbor: two distinct external neighbors could be joined through that component. Neither can be $`t`$. This would give a cut vertex separating the component from the sink, impossible in a smallest counterexample. The finite interpolation above leaves open paths with more than four edges.
