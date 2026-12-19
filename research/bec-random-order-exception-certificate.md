# A universal random-order certificate for small BEC exceptions

**Scope:** Structured exact-product BEC result. An arbitrary exceptional graph can be prepacked without a coloring or component hypothesis when its order and internal maximum degree meet a simple product bound. Direct written self-audit; no independent mathematical review, formal verification, priority claim, or unrestricted resolution.

Use the degree regime, original target upper-cut condition and final core assumptions of the [weighted transfer](bec-weighted-core-interface.md). Let E have order t=o(γ²n), and retain the fixed core-side attachment cap. Put d=Δ(F[E]). If

~~~math
t+a d\le n,
~~~

then the graphs pack at exact product. In particular **any** exceptional graph of order at most n−ab may be booked, whatever its chromatic number or connections. For the no-pointwise-local-sparsity version, use the [canonical completion](bec-canonical-dense-neighborhood-peeling.md) instead, with E covering the tight targets and meeting its cut and core-side assumptions.

## Proof

Choose a uniform random order of E, and write d_i for the number of earlier exceptional neighbors of the target in slot i. The raw pool lower bound of [reciprocal prepacking](bec-reciprocal-prepacking-budget.md) satisfies

~~~math
L_i=n-i+1-a d_i\ge 1+a(d-d_i)>0.
~~~

Hence every order is feasible, but the worst-slot pool may be only one. We choose an order for which the sum of the reciprocals is small. For a fixed target v of internal degree d_v, its number of earlier neighbors is uniform on {0,…,d_v}, since its rank among itself and its neighbors is uniform. For d≥b/2,

~~~math
\mathbb E\min(1,a/L_i)\le
\frac{2}{d_v+1}\sum_{j=0}^{d_v}\frac{1}{d-j+1}
\le \frac{2H_{d+1}}{d+1}=O(\log b/b)
~~~

when evaluated at v's random slot. The second inequality uses monotonicity of the average of the initial segment of the increasing sequence 1/(d−j+1). No independence of vertex ranks is claimed or needed. Thus the expected reciprocal cost of the full order is O(t log b/b)=o(a), using t=o(γ²n), n≤2ab and γ=Θ(1/log n). If d<b/2, all pools are at least n/2−t, so the cost is directly O(at/n)=o(a). Fix one order with cost no greater than its expectation. The deterministic raw-pool criterion plus conditional occupancy from the earlier reciprocal theorem now gives a legal prepack with weighted row load at most σab. Apply the weighted transfer, or its canonical variant when the exception is defined by the tight target closure.

In particular, combine this with [degree-centered random padding](bec-random-padding-exception-budget.md): whenever the verified upper discrepancy bounds the canonical closed exception's size by n−ab, no additional structural theorem about that exceptional graph is needed.

## Sharp-pool equality family

Let even a=b, n=b²+2b, and choose even r asymptotic to √b. Take t=br exceptional vertices, and put **any** simple d-regular graph on these vertices, where d=b+2−r is even. Then t+ad=n. Give each exceptional vertex r−2 distinct core neighbors, distributing the demands by cycling consecutively through the bulk core. The bulk endpoints receive O(1) attachments since the total is O(br²)=O(b²). Use a regular spectral circulant in the bulk of degree the largest even integer at most b minus that maximum attachment degree. The bulk high neighborhoods are sparse; the core-side cap is immediate. The normalized cut error is bounded by the old spectral term O(√(b log n)/(bγ²)) and O(t/(γ⁴n)) for exceptional edges and degree correction, both o(γ²). All exceptional vertices have full original target degree b, and a b-regular source attains exact product n+1. The theorem applies to arbitrary capped sources, and to every choice of the exceptional d-regular graph.

For any order of this exception, its last vertex has d earlier neighbors and raw lower bound L_t=1. Using that single worst slot for all t positions would give a bound of order b^(3/2), even though a chosen random order has expected reciprocal cost O(√b log b)=o(a). This is the difference between the product certificate and a uniform fixed-slack insertion test.

## Stratified order certificate

The same calculation allows a small high-pressure prefix, or several stages. Partition E into ordered stages and let T_j be the cumulative number of slots through stage j. For a vertex v in stage j let p_v be its degree into previous stages and q_v its degree within its own stage. Put D_j=⌊(n−T_j)/a⌋. If p_v+q_v≤D_j everywhere and

~~~math
\sum_j\sum_{v\text{ in stage }j}
\frac{2}{q_v+1}\sum_{h=0}^{q_v}\frac1{1+D_j-p_v-h}=o(a),
~~~

then a legal prepack meeting the weighted cap exists. Indeed, independently uniformly order each stage. Its earlier-neighbor count for v is p_v plus a uniform rank in 0,…,q_v, and L_i≥1+a(D_j-p_v-h). This proves exactly the displayed upper bound on the expected reciprocal budget. Positivity holds identically, so one can again fix an order of small cost before sampling labels. This certificate allows an initially booked set of full-degree targets even if their degree violates the final global order/degree test.

For example, at balanced equality take even b and even r asymptotic to √b. Make a first stage A of size b+1, a clique minus a spanning cycle, and a second stage B of size br. Give each A vertex two distinct neighbors in B, without reusing any B endpoint. On B put an arbitrary (b−r−1)-regular graph; the size is even so such graphs exist. The first-stage internal degree is b−2, and the second-stage degree involving either stage is at most b−r. The thresholds D_1 and D_2 are b and b−r, respectively. Within both stages q_v is of order b, so the sum in the criterion is O(r log b)=o(b). Each A vertex has internal exceptional degree b, and |E|≫b, so the global t+ad condition fails. Complete each B vertex to degree b with bulk-core neighbors, distributing the O(br²) incidences cyclically. A regular spectral bulk minus the O(1) attachment allowance verifies the same cut and local-core conditions as above. This exact-product witness illustrates a dense booked prefix with links into a much larger second stage, without a structural assumption on its second-stage graph besides degree.

**Audit and attribution.** The random order is first fixed by averaging; the subsequent uniform legal assignments use the conditional moment argument on that fixed order. The convention t+ad≤n, not n+1, ensures a positive last-slot bound. The construction is a sufficient result, not a nonpacking statement if that inequality fails. Completion follows the prior weighted/legal-board proof and [Kim–Liu's rotation](https://arxiv.org/html/2612.10346v1).
