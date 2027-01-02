# Coupled private flows have simultaneously connected supports

In the original smallest cubic nonflow graph, fix any two disjoint edges. One can choose compatible flows with precisely those respective single zero edges so that **all six projective states in their two-dimensional span have connected bridgeless physical support**, after isolated vertices are deleted. One private flow may be fixed in advance.

The proof patches actual currents across an agreement boundary. If that boundary separates the two private zeros, the patch gives a nowhere-zero five-flow on the original graph. Otherwise a finite objective normalizes all four nonzero ratios simultaneously. This does not compare the GI12 negative-family objective or bound original graph order.

Use the [actual deletion and suppression guards](FULL-FOUR-PORT-RESPONSE.md#1-actual-source-and-deletion-guards), the [single-zero witnesses ZT9](FULL-FOUR-PORT-RESPONSE.md#5-every-physical-edge-is-essential-in-some-mixed-ratio-cover), and the [original-minimum source scope](README.md#target-and-sources). The separate [GI12 minimum](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#8-the-flexible-graph-is-a-forest-at-a-joint-minimum) is not preserved by assertion.

The [three-private-flow continuation](THREE-PRIVATE-FLOW-NORMALIZATION.md) chooses an independent third flow and normalizes all three coordinate pencils simultaneously. All fifteen projective states on those pencils have connected bridgeless physical support; the remaining sixteen states and the original-graph forcing question stay open.

## 1. Actual source and agreement classes

Let G be the original connected simple cubic bridgeless nonflow graph used in ZT9. In particular G is three-edge-connected, cyclically six-edge-connected and has girth at least eleven. Fix two distinct disjoint physical edges e,f. The original reversed pole edges are permitted, but the argument applies to any such pair.

The deletion proof supplies a flow $`\phi`$ on all physical edges of G with precisely e zero, and a flow $`\psi`$ with precisely f zero. Throughout, flow means an $`\mathbb F_5`$ circulation with respect to one fixed orientation of G. To recall the actual minimum return: $`G-e`$ is connected and bridgeless; suppressing its two degree-two endpoints gives a smaller simple bridgeless cubic graph. A loop or parallel pair would lift to a G cycle of length at most three or four, respectively, contradicting girth. A flow on the smaller graph lifts to $`G-e`$, and assigning zero to e preserves every original vertex equation. The same argument applies to f.

The two flows are linearly independent. For every physical edge g other than e,f define

```math
\rho(g)=\frac{\psi(g)}{\phi(g)}\in\mathbb F_5^\times.
```

This ratio is independent of reversing the fixed orientation of g. The edges e and f are retained separately as the formal projective labels infinity and zero, respectively; neither receives a label in $`\mathbb F_5^\times`$. For each nonzero r put

```math
E_r=\{g:\psi(g)=r\phi(g)\}.\tag{CP1}
```

Thus e,f lie in no $`E_r`$. The four classes partition $`E(G)\setminus\{e,f\}`$. For $`h_r=\psi-r\phi`$, its exact zero set is $`E_r`$, and

```math
h_r(e)=\psi(e)\ne0,\qquad h_r(f)=-r\phi(f)\ne0.\tag{CP2}
```

Every $`E_r`$ is nonempty: otherwise $`h_r`$ would already be an NZ5 flow on the original G.

The edge labels have an additional cubic constraint. If two incident edges at a vertex belong to $`E_r`$, conservation for $`h_r`$ forces the third to belong to $`E_r`$ too. Consequently no $`E_r`$ has degree two at a vertex. Its possible degrees are zero, one and three. The degree-three case cannot occur at an endpoint of e or f. Away from those four endpoints, the three finite ratios are therefore either all equal or pairwise distinct. At an endpoint of one zero edge the other two finite ratios are distinct: otherwise the same conservation argument would force the zero edge into $`E_r`$.

In the pairwise-distinct finite case there is also a literal arithmetic relation. Write the outward $`\phi`$ currents as $`(a,a,-2a)`$, ordering the three incidences accordingly. Every nonzero conserved cubic $`\mathbb F_5`$ triple has this form. If their ratios are $`r_1,r_2,r_3`$, conservation for $`\psi`$ gives

```math
r_1+r_2=2r_3.\tag{CP3}
```

This incidence relation does not independently prescribe choices at different vertices. All physical exterior edges remain.

## 2. A cut patch removes separated private zeros

Fix r and a connected component C of the spanning graph $`G-E_r`$. Its physical boundary in G lies in $`E_r`$. Hence $`\phi`$ and $`\psi/r`$ agree on every boundary edge, with the actual fixed orientation and sign; no terminal identification or quotient is used.

Define $`\phi^C`$ on the original G by using $`\psi/r`$ on every edge with both endpoints in C and $`\phi`$ on all other edges. On a boundary edge this definition leaves $`\phi`$, which is already $`\psi/r`$. Thus at every vertex of C all three incident currents equal those of $`\psi/r`$, while at every vertex outside C all three equal those of $`\phi`$. Both are circulations, so $`\phi^C`$ is a circulation. This proves the patch using the original physical incidences, including any agreement edge internal to C.

Because e,f are absent from $`E_r`$, each has both endpoints in a single component of $`G-E_r`$. If C contains e but not f, then $`\phi^C`$ is nonzero everywhere: on and inside C it uses $`\psi/r`$, whose sole zero f is outside; outside C it uses $`\phi`$, whose sole zero e is inside. This contradicts the original nonflow assumption. Therefore

```math
\begin{gathered}
\text{For every }r\in\mathbb F_5^\times,\ e\text{ and }f\text{ belong to the same}
\\ \text{connected component of }G-E_r.
\end{gathered}\tag{CP4}
```

This conclusion holds for every pair of private flows, before any optimization. It is stronger than separately saying that the four ratio classes occur: no entire agreement class can separate the two physical private-zero edges.

If C avoids both e and f instead, exactly the same patch leaves $`\phi^C`$ with precisely e zero. The second private flow $`\psi`$ is unchanged. On every edge internal to C, and on every physical boundary edge of C, the new ratio $`\psi/\phi^C`$ equals r. In particular all vertices of C become monochromatic of ratio r. No ratio at a vertex outside C changes, since no edge incident with an outside vertex changes its current.

## 3. One finite objective normalizes all four ratios

Fix any one actual f-private flow $`\psi`$. Among all actual e-private flows $`\phi`$, maximize

```math
M(\phi,\psi)=\bigl|\{v:\text{all three incident edges have one common ratio in }
\mathbb F_5^\times\}\bigr|.\tag{CP5}
```

This is a nonempty finite domain, since the flows take values in a finite field and an e-private flow exists by Section 1. The objective has no relation asserted to $`|\mathcal B(A)|`$ or to the later GI12 objectives.

Take such a maximizing $`\phi`$ and fix any r. By CP4, there is a component $`C_r`$ of $`G-E_r`$ containing both e and f. Suppose another component C contains a physical edge. It avoids e,f. Since G is connected and C is proper, its G boundary is nonempty. Choose a boundary edge and its endpoint v in C. Because C is a nontrivial connected component, v also has an incident edge of $`G-E_r`$: otherwise v would be isolated in that graph. Thus v has at least one incident ratio r and at least one incident ratio different from r. It is not monochromatic. The no-degree-two observation also shows its two remaining ratios are distinct, although that extra fact is not needed for strictness.

Apply the actual patch of Section 2. Every vertex of C becomes monochromatic r, including v. Vertices already monochromatic in C remain monochromatic, and all vertices outside C retain their ratios. Hence M strictly increases. The patch remains in the exact e-private domain, with $`\psi`$ fixed, contradicting CP5.

Since the same single maximizer is tested against each of the four r values, the conclusion is simultaneous:

```math
\begin{gathered}
\text{For every }r\in\mathbb F_5^\times,\ G-E_r\text{ has exactly one component}
\\ \text{containing edges. It contains both }e\text{ and }f.
\\ \text{Every other component is an isolated vertex whose}
\\ \text{three physical incident edges all belong to }E_r.
\end{gathered}\tag{CP6}
```

Equivalently, after deleting its zero coordinates and isolated vertices, each $`h_r`$ has connected support. Such support is bridgeless: if a physical edge were a bridge of its support, summing the conserved current over one shore would force that nonzero edge current to be zero. The support has only degrees two and three; degree zero is exactly a removed r-monochromatic vertex. No degree-one support vertex is possible, either by conservation or by the degree list in Section 1.

The two axis flows $`\phi`$ and $`\psi`$ also have connected bridgeless supports, namely $`G-e`$ and $`G-f`$. Therefore the actual two-dimensional subspace

```math
L=\mathop{\mathrm{span}}_{\mathbb F_5}\{\phi,\psi\}
```

has the following six-projective-state property: every nonzero vector in L has connected bridgeless physical support after isolated vertices are deleted. Its two axis states have exactly one zero edge each, and its other four projective states have the nonempty zero sets $`E_r`$ and both e,f nonzero. This is a statement about these actual compatible flows, not six independently selected responses.

## 4. Exact scope and the remaining forcing problem

The patch either yields an NZ5 flow on the original G immediately, or yields the simultaneous normalization CP6 by changing one private flow while fixing the other. It retains every original vertex equation, boundary edge current, zero edge and physical incidence. It uses no generic cover-rank theorem and no graph enumeration.

CP6 does not bound the numbers or sizes of monochromatic regions, the sizes of the four agreement classes, or the number of pairwise-distinct ratio vertices. Their physical ports remain present. In particular it does not infer a small original separator from connected supports, and it does not replace a support by an ordinary smaller response representative.

Although a private flow can be converted to a unit-defect allocation by restoring its zero edge with a suitable current in $`\{2,-2\}`$, the patch above has not been shown to preserve or decrease the complete GI12 negative family. Its finite maximization is solely within the fixed private-zero flow domain. A tensor-to-GI primary-minimum comparison, an original smaller-graph return, and a finite-core/order bound remain open.

## Written-proof review

The author wrote and read the complete CP1–CP6 argument. The coordinating reviewer and the independent Mahler reviewer each read the complete actual draft and passed it. These reviews include the physical agreement-boundary patch, fixed-second-flow finite maximization, strict gain at an actual boundary vertex and all six simultaneous supports. The independent reviewer also reopened the saved ZT deletion and suppression arguments. No new external theorem, numerical test or formal verification is claimed.

The author, coordinating reviewer and independent Mahler reviewer each read the complete saved proof and both navigation diffs and passed the final package. The result retains the exact physical supports and does not establish a GI12 primary-objective comparison or an order bound.
