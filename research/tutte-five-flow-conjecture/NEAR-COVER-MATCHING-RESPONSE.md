# Near-cover matchings and a six-marker oddness response

Every physical leaf matching gives two ordinary matchings with exact
deficiencies. When both correction poles are reversed and only two
leaves are unmatched, one is a perfect matching of the original
graph. Its complementary two-factor has exactly six odd circuits,
with one of six specified vertices on each. This remains true for
every independent alternation on the even components of the cover.
It also supplies a cyclic cut of size between six and eleven.

These conclusions are conditional on the stated pole types and
two-leaf deficiency. No upper bound on the deficiency, forced
improving exchange or finite-core bound is proved.

## 1. Component and endpoint response of an arbitrary matching

Use the [full allocation minimum](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#8-the-flexible-graph-is-a-forest-at-a-joint-minimum),
its [pole normalization](POLE-TRANSPORT-AND-TWO-CHAIN-ROUTING.md#2-the-two-pole-components-are-explicit)
and the [physical leaf graph](PHYSICAL-LEAF-DEFICIENCY.md#1-the-exact-minimum-and-the-signed-path-counts).
The original graph $`G`$ is the simple cubic minimum nonflow graph,
in particular cyclically six-edge-connected. Write $`A`$ for the
selected side of the bisection and $`F`$ for the flexible forest.
Let $`f_p,f_q\in\{0,1\}`$ be the flexible degrees of the correction
poles.

Let $`N\subseteq E_{\rm leaf}`$ be any physical matching, and let
$`u`$ be its number of unmatched pole-free flexible leaves. Put
$`B=F\cup N`$ and $`f=f_p+f_q`$. The two pole components are
untouched: there are $`a=2-f`$ isolated vertices and $`f`$
monochromatic two-vertex edges. Each other component of $`B`$ is
a cycle or path, and exactly its unmatched leaves have degree one.
Thus there are precisely $`u/2`$ nonpole path components.

Every cycle of $`B`$ is even by the proof of
[PB3](PHYSICAL-LEAF-DEFICIENCY.md#3-a-full-physical-cover-makes-all-nonpole-cycles-even):
all of its leaves are matched within that component. A path $`Q`$
of $`B`$ contains whole old flexible paths joined by $`N`$ edges.
Each such joining edge cancels one selected and one unselected leaf
in the sum of leaf colours. Only the two unmatched endpoints remain.
Each old flexible path has vertex-colour difference equal to three
halves its leaf-colour difference, including the two-vertex case.
Consequently

```math
 |V(Q)\cap A|-|V(Q)\setminus A|
 =\frac32\bigl(
 |\partial_{\rm end}Q\cap A|
 -|\partial_{\rm end}Q\setminus A|\bigr).
 \tag{NP1}
```

Opposite-colour endpoints therefore give an even-order path with
equal colour counts. Equal-colour endpoints give an odd-order path
with colour difference three or minus three. This describes parity
and colour counts, not path length or a full boundary-flow relation.

## 2. Two simultaneous ordinary matchings

Let $`r_e,r_o`$ count the even- and odd-order nonpole paths of
$`B`$, so $`r_e+r_o=u/2`$. On each even cycle take its two
alternating perfect matchings, one for $`M_1`$ and the other for
$`M_2`$. On each path take its two alternating edge sets. Add
each of the $`f`$ reversed-pole edges to both matchings, and add
nothing at the $`a`$ isolated poles.

These are two ordinary matchings of $`G`$. Their only common
edges are the reversed-pole edges. On an odd-order path, one
alternating matching misses one endpoint and the other misses the
other endpoint. On an even-order path, one covers the entire path
and the other misses both endpoints; their assignments are free.
If $`t`$ of the $`r_e`$ even paths assign their two omissions
to $`M_1`$, the deficiencies $`D_i=|V(G)|-2|M_i|`$ satisfy

```math
 \begin{aligned}
 D_1&=a+r_o+2t,
 &D_2&=a+r_o+2(r_e-t),
 \\ D_1+D_2&=u+4-2f,
 &M_1\cap M_2&=\{\text{reversed-pole edges}\}.
 \end{aligned}
 \tag{NP2}
```

The integer $`a+r_o`$ is even: all cycle components and pole
edges have even order, while the $`a`$ isolates and $`r_o`$
odd paths account for the parity of the even order of $`G`$.
Choosing $`t`$ nearest $`r_e/2`$ makes $`|D_1-D_2|\le2`$.
Completing these matchings may require long alternating paths and
may introduce uncontrolled overlap.

## 3. Reversed poles with exactly two unmatched leaves

Assume $`f_p=f_q=1`$ and $`u=2`$. By
[PB4](PHYSICAL-LEAF-DEFICIENCY.md#6-consequence-and-the-remaining-matching-problem)
this is the smallest possible physical deficiency. PB1 gives equal
numbers of selected and unselected leaves, and every edge of $`N`$
matches opposite colours. The unmatched leaves $`\alpha,\beta`$
therefore have opposite colours. There is one nonpole path $`P`$
of $`B`$, and NP1 says that its order is even.

Choose $`M_1`$ to cover $`P`$ and $`M_2`$ to omit its
endpoints. Then $`M_1`$ is a perfect matching of the **original**
$`G`$, $`M_2`$ exposes exactly $`\alpha,\beta`$, and their
intersection is precisely the two pole edges $`e_p,e_q`$. This
works for every independent choice of the two alternations on each
even cycle component of $`B`$.

Let $`C=G-M_1`$ be the complementary two-factor and put

```math
 T=\{\alpha,\beta\}\cup V(e_p)\cup V(e_q).
```

These six vertices are distinct, since $`P`$ and the two pole
components are disjoint. Every vertex outside $`T`$ has exactly
one incident edge of $`M_2`$ in $`C`$. Every vertex of $`T`$
has none: the first two are exposed by $`M_2`$, and the remaining
four use an edge of $`M_1\cap M_2`$. For each circuit $`Q`$
of $`C`$, counting ends of $`M_2`$ edges gives

```math
 |V(Q)|\equiv |V(Q)\cap T|\pmod2.
```

Every odd circuit of $`C`$ contains a marker, so there are at
most six. [Mazzuoccolo--Steffen, arXiv:1412.5398v1, Theorem 1.2,
printed page 2](https://arxiv.org/pdf/1412.5398v1)
gives a nowhere-zero five-flow on every cyclically six-edge-connected
cubic graph of oddness at most four. Since $`G`$ is the assumed
counterexample and its oddness is even, $`\omega(G)\ge6`$. Hence

```math
 \begin{gathered}
 \omega(G)=6,
 \\ C\text{ has exactly six odd circuits, each containing one marker},
 \\ \text{every other circuit of }C\text{ is even and marker-free}.
 \end{gathered}
 \tag{NP3}
```

This holds for every choice of the even-$`B`$-cycle alternations
in $`M_1`$. It is a necessary circuit-separation response; it does
not assert that a choice merging two markers must exist.

## 4. Augmentation cost and a separating cyclic cut

Let $`Q`$ be any physical vertex-simple $`M_2`$-augmenting
path from $`\alpha`$ to $`\beta`$. The path $`P`$ above is
already one such path, so existence requires no additional matching
theorem. Its overlap with $`M_1`$ may be large. Flipping $`Q`$
gives a perfect matching $`M_2'`$. If $`r`$ common pole edges
are deleted and $`s`$ newly added edges belong to $`M_1`$, then

```math
 |M_1\cap M_2'|=2-r+s.
```

[Steffen, arXiv:1306.5645v1, Theorem 1.2, printed page 2](https://arxiv.org/pdf/1306.5645v1)
gives a nowhere-zero five-flow on a cyclically six-edge-connected
cubic graph whenever two perfect matchings intersect in at most
two edges. Applied to the original $`G`$, it forces

```math
 s-r\ge1.
 \tag{NP4}
```

After any further alternating-cycle adjustments yielding a perfect
matching, the final overlap must still be at least three. A shortest
ordinary route need not control this weighted matching cost.

There is also a small-cut consequence of NP3.
[Steffen, arXiv:math/0607077v2, Theorem 2, printed page 2](https://arxiv.org/pdf/math/0607077v2)
gives a five-flow when
$`m_G^*\ge(5/2)\omega(G)-3`$. Here $`m_G^*`$ is the maximum,
over minimum two-factors, of the minimum cut size separating two
odd circuits of that factor. A nonflow with $`\omega(G)=6`$
therefore has $`m_G^*<12`$. The factor $`C`$ in NP3 is
minimum, so its odd-circuit separation parameter is at most eleven.
There is an edge cut of size at most eleven whose deletion separates
two whole odd circuits of $`C`$. Cyclic six-edge-connectivity gives
the lower bound six.

Thus the cut separates at least two of the six marked odd circuits
and has size between six and eleven. This does not bound either
shore order, the number of such cuts or the augmenting-path length.
The use of the source's minimum-factor parameter is essential.

## 5. Tertiary minimality retains both previous objectives

One may minimize $`u_{\min}`$ over all full GI12 minimizers.
An allocation exchange is admissible for this comparison only after
it preserves both the minimum negative-family count and the minimum
number of flexible edges. Changing $`N`$ within the same physical
leaf graph preserves those objectives but cannot change
$`u_{\min}`$. The matchings of NP2 change neither the bisection
nor the allocation, and give no such improving exchange.

The remaining possibilities include a zero-cost allocation exchange
changing the leaf graph, or a forced low-overlap augmentation in the
NP3 geometry. Neither is established. No upper bound for $`u`$,
general reduction to $`u=2`$ or finite-core conclusion is claimed.

## Written-proof review

The coordinating and independent three-flow researchers read the
complete actual NP1--NP4 proof against the saved PT and PB data.
Both mathematical reviews passed. The primary theorem statements
above were actually read, including the maximum over minimum factors
in the definition of $`m_G^*`$. The checks retained the conditional
reversed-pole scope and every independent even-cycle alternation.

Both reviewers then read and passed the complete saved proof and both
navigation diffs at the recorded physical hashes. The five local proof
targets and scoped Markdown checks passed. The final change records
only these completed reviews. No numerical test or formal verification
is claimed.
