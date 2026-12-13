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

**Audit and attribution.** The random order is first fixed by averaging; the subsequent uniform legal assignments use the conditional moment argument on that fixed order. The convention t+ad≤n, not n+1, ensures a positive last-slot bound. The construction is a sufficient result, not a nonpacking statement if that inequality fails. Completion follows the prior weighted/legal-board proof and [Kim–Liu's rotation](https://arxiv.org/html/2612.10346v1).
