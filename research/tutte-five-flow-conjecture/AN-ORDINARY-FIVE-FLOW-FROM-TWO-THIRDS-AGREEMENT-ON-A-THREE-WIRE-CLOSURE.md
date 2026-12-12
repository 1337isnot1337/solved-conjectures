# An ordinary five-flow from two-thirds agreement on a three-wire closure

Cut three distinct edges of a finite graph to give three incoming and three outgoing ports. Restoring the three edges is the **wire closure**. In a different closure attach the input triple to one cubic vertex and the output triple to another. Write $`B`$ for the number of nowhere-zero $`\mathbb F_5`$-flows of this **cap closure**, and $`Z`$ for the number of nowhere-zero flows of the original graph. The two ways of closing may impose different totals across the three edges: the cap closure forces the total to be zero and the original permits any total.

At either cap a balanced nonzero triple is a permutation of $`(a,a,-2a)`$. Its category is the exceptional label together with the magnitude $`\{a,-a\}`$ of the repeated amplitude. Choose a permutation of the three labels and, independently for each input label, prescribe whether the repeated magnitude is to be preserved or switched. This gives a permutation of the six categories. Let $`A`$ count cap flows that follow the prescription. For **every finite graph, three chosen edges, choice of directions, and category prescription**,
```math
                 6Z+2B\ \ge\ 3A.
```
In particular, if $`Z=0`$ then at most two thirds of the cap flows can follow any one category permutation. If all do, the original graph admits at least $`B/6`$ ordinary five-flows. No connectivity, girth or coloring condition is needed for the inequality.

## Consequences for rings

Suppose a ring consists of arbitrary six-port fragments, each with a flowable cap closure. Connect the three outputs of each fragment to the three inputs of its successor by any bijection. Opening the ring at one interface and capping its ends forces zero total also at every intermediate interface. The resulting count $`B`$ is positive: in the zero-total sector every normalized local transfer is doubly stochastic, as follows by restoring one cap and using the three-port partition formula. [The uniform three-port marginals](A-FINITE-TRANSFER-CORE-AND-NONVANISHING-FOR-RINGS-OF-SIX-PORT-GRAPHS.md#the-uniform-marginals)

If every fragment transmits its input category deterministically, the entire balanced arc does so. Its category permutation is the composition, including the seam permutations. Consequently **every such ring admits at least $`B/6`$ nowhere-zero five-flows**, even when the balanced sector itself has no return. Magnitude switches and sign reversals at arbitrary fragments are allowed.

More generally, on each fragment choose any equivariant category permutation and let $`\varepsilon_j`$ be the fraction of its cap flows failing this prescription. Under a uniformly chosen end-capped flow of the whole arc, each local input is uniform on the twelve balanced triples, and its transition law conditional on the input is its local normalized transfer. Indeed all prefixes have constant column sums and all suffixes have constant row sums. By the union bound the fraction following the composed category prescription is at least $`1-\sum_j\varepsilon_j`$. Therefore
```math
          Z\ \ge\ \frac B6\left(1-3\sum_j\varepsilon_j\right).
```
One fragment with agreement greater than two thirds and any number of deterministic fragments suffice. The same criterion applies to arbitrarily many variable fragments when the sum of their disagreement probabilities is less than one third. It does not require the presence of a separately colored cap pair. Conversely any putative counterexample must satisfy the two-thirds bound at every choice of three opened edges with flowable cap closure.

## A uniform current for networks that branch

For a single fragment let $`U`$ be the number of its extensions when all three incoming and all three outgoing currents equal the same prescribed $`a\ne0`$. This word has nonzero total. Its count is independent of $`a`$ by scaling. Continue to count ordinary cap flows, including all four scalar multiples, in $`A,B`$.

* If the category prescription preserves magnitude at all three labels, then $`24U+B\ge2A`$.
* If it switches magnitude at exactly one label, then $`24U+2B\ge3A`$.

Thus agreement greater than one half suffices in the first case, and greater than two thirds in the second. In particular any exact signed port permutation on balanced triples transmits the uniform nonzero triple **with its original sign**, including a fragment that reverses all exact signs on balanced inputs. At full agreement in the first case $`U\ge B/24`$.

Now take an arbitrary network of such fragments, wiring each outgoing port to an incoming port. The three outputs of a fragment can go to three unrelated successors. When each local majority test above is strict, assign the same current to every connecting wire and choose an extension independently within each fragment. This supplies at least $`4\prod_j U_j`$ ordinary flows on a nonempty closed network; the four global amplitudes give disjoint sets of flows. Alternatively, start with any undirected six-regular multigraph and orient an Euler circuit in each component. At each site insert a fragment satisfying one of the tests on the split prescribed by this orientation. In particular any collection satisfying the tests for all possible local three-against-three splits admits arbitrary undirected wiring. This gives network nonvanishing without a ring decomposition.

## Exact identities in the partition space

Work with outward currents $`w=(x,-y)`$ and choose one representative per common nonzero scalar by $`w_0=1`$. There are 205 conserved projective words on six nonzero ports. In a graph response the number $`F(w)`$ of extensions has the form
```math
   F(w)=\sum_{\pi}c_\pi I_\pi(w),\qquad
   I_\pi(w)=\mathbf1_{\{\text{each block of }\pi\text{ has zero current sum}\}},
   \qquad F(w)\ge0 .
```
There are 41 partitions without singleton blocks. Inclusion–exclusion on internal edges set to zero gives this formula: the remaining edge variables solve a conservation system precisely when every component has zero net prescribed current, and then the number of solutions is a power of five independent of the word. A singleton block cannot conserve its nonzero current.

Let $`b(w),a(w),z(w)`$ indicate, respectively, that both triples are balanced, that they additionally follow the chosen prescription, and that $`x=y`$ for the actual closing wires. Relabel output ports to absorb any specified closing permutation. Let $`u(w)`$ indicate the projective uniform word. Thus $`\sum bF=B/4`$, $`\sum aF=A/4`$, $`\sum zF=Z/4`$, and $`\sum uF=U`$.

For each required functional $`L`$ the [standalone exact certificate](verify_closure_category_agreement.py) gives a positive integer $`d`$ and nonnegative integral weights $`c(w)`$ satisfying the following finite identity on **every** partition column:
```math
      d\sum_w L(w) I_\pi(w)=\sum_w c(w) I_\pi(w).
```
For the closure inequality use $`L=6z+2b-3a`$. Simultaneous relabeling of input and output leaves the closing wires unchanged. For an identity or a three-cycle prescription it suffices to specify the number of switched labels. For a transposition specify also whether its fixed label switches. This accounts for fourteen symmetry classes of prescriptions. For the uniform current the two triples may be relabeled independently to make the prescribed permutation the identity. Use $`L=6u+b-2a`$ or $`L=6u+2b-3a`$ according to the number of switches. Multiplication of the column identities by the coefficients of $`F`$ and summation gives $`d\sum_w L(w)F(w)\ge0`$ in all cases.

The verifier gives the weights by orbit of the 205 words and checks the identities by integer arithmetic, without a numerical optimizer or a graph search. It also gives three nonnegative integral vectors in the partition span. One has $`Z=0`$ and $`A=2B/3`$, one has $`A=B`$ and $`Z=B/6`$, and one has $`U=0`$ and $`A=B/2`$ for a magnitude-preserving prescription. Thus these three constants are sharp in the nonnegative partition space. The examples certify the limitation of the linear inequalities; their realization by graphs is not assumed.
