# Bootstrap prepacking of heavy interface columns

**Scope:** Exact-product graph packing in a structured host class, for arbitrary capped source. Heavy core columns may be promoted into the exceptional prepack, including when their number is much larger than either degree cap. Unrestricted Bollobás–Eldridge–Catlin remains open. Direct written self-audit; no independent review, formal verification, or priority claim.

## Statement

Use the degree regime, centered oriented upper-cut hypothesis and scale γ of the [attached-island transfer](https://github.com/1337isnot1337/solved-conjectures/blob/08adbaf56cba3cd8a2dd39be1e813eb679cfc16e/results/bec-matched-triangle-factors/ATTACHED-DENSE-ISLANDS.md). Let σ be a sufficiently small constant for the [weighted transfer](bec-weighted-core-interface.md). Fix constants 0 < θ ≤ σ and δ > 0. Let I be an initial exceptional set of order o(γ²n) with a legal prepack, after augmenting the source within cap a. Assume the initial prepack's weighted load at every unused source row, measured into the complement of I, is at most σab/2.

Starting from I, repeatedly add a target with more than θb neighbors already in the set, until none remains. Suppose an order of these additions exists in which each added target has **at most (1−δ)b** neighbors in the set at the moment of addition. Write J for the added targets and C for the final complement. Suppose a fixed positive fraction of C have internal degree at least b/2 and each such target's internal neighborhood has density at most one half. Then the graphs pack for sufficiently large n under the exact product cap (a+1)(b+1) ≤ n+1. The proof applies to every legal initial prepack with the stated weighted row budget. One sufficient condition for the ordering requirement is that each added target have at most (1−δ)b neighbors in the final exceptional set.

## The closure cannot become macroscopic

This part holds for every addition order, without the upper limit (1−δ)b. Fix q > 0. If the process reaches ⌈qγ²n⌉ additions, let T be the first that many added targets and W = I ∪ T. Each added target has more than θb neighbors in I or earlier in T. Counting those oriented incidences gives e_ord(W,T) > θb|T|. But both W and T are eligible in the centered upper-cut bound, and all degrees are at most b. Hence

~~~math
e_{\rm ord}(W,T)\le (1+\rho)\frac{b}{n}|W||T|=o(b|T|).
~~~

The contradiction for every fixed q shows |J|=o(γ²n). This uses a cut in the full original target, not in the shrinking core.

## Legality and weighted load during prepacking

Follow the specified addition order. Assign each newly added target j a uniform random source among the unused ones that are legal relative to all currently booked pairs. If k of j's blue neighbors have already been booked, each of their source labels forbids at most a candidates, regardless of overlaps. Thus at least n−|I∪J|−ak ≥ δn−o(n) ≥ δn/2 candidates remain, using ab≤n. The assignment is legal at every stage, including edges within J.

For a fixed source row x let X count its neighbors used to fill J. At each step and conditional on the entire previous history, the chance of a hit is at most p=2a/(δn). This includes rows that might themselves have already been used. Iterating the conditional moment bound at exponent 1 gives

~~~math
\mathbb E\exp(X)\le (1+(e-1)p)^{|J|}
\le \exp((e-1)p|J|)=\exp(o(a)).
~~~

Therefore Pr[X>σa/2] ≤ exp(−σa/2+o(a)). Since a≥log^14 n, a union bound over all n rows gives a legal extension with X≤σa/2 everywhere. No independence between stages was assumed. The new source labels add weight at most bX in any remaining row, and the original labels can only lose weight when measured into C. The extended prepack therefore obeys the σab weighted bound. Every column of C sees at most θb ≤ σb exceptional targets by termination. The weighted transfer now applies: it requires a legal prepack of small total order, not any particular partition of that prepack. The original target's centered cut estimate still applies, including to padded cuts used in the final rotation. This completes the proof.

## Exact-product witness with more than b promoted columns

Use even a=b and n=b²+2b, r=⌊b^(1/6)⌋, and d=⌊αb⌋ for a fixed 0<α<σ/4. Form r disjoint initial pieces of size b+1, each a clique minus an even-degree circulant of degree 2⌈d/2⌉. Give each piece an associated block of d targets of J. Connect each such target to b/2 vertices in its piece, rotating consecutively through a cyclic list of b+1 vertices across the d demands. There are no repeated edges, and any piece vertex gets at most d attachments. It therefore stays within cap b. There are no edges within J. Give each J target b/2 further neighbors in C, also distributing these demands consecutively around the entire C. This gives every J target total degree b. The maximum attachment to J at any vertex of C is O(r), and there are no I–C edges.

The initial I pieces each use a different full equitable independent source class, available by Hajnal–Szemerédi as in the attached-island transfer. The initial weighted source-row sum is at most ad≤σab/2, since every initial image has at most d neighbors outside I. All rd targets of J exceed θb neighbors in I for θ sufficiently small, but each has exactly b/2 neighbors in the booked set when added, so δ=1/2 works. No C vertex is then eligible, since its exceptional degree is O(r). Thus |J|=Θ(rb)≫b, and the prior pointwise core cap relative to I fails on every vertex of J.

On C use a regular circulant of degree the largest even integer at most b minus the maximum attachment at a C vertex. Use any of the [spectral circulants from the prior construction](https://github.com/1337isnot1337/solved-conjectures/blob/08adbaf56cba3cd8a2dd39be1e813eb679cfc16e/results/bec-matched-triangle-factors/EXACT-SPECTRAL-HOSTS.md) with centered norm O(√(b log n)). Then all C vertices have internal degree at least b/2, and the spectral bound on each internal neighborhood gives density o(1). Zero extension of the C graph rather than centering at |C| costs O(|I∪J|/n) in the normalized cut estimate. Its spectral error on sets of size ≥qγ²n is O(√(b log n)/(bγ²)) with q fixed. All edges touching I∪J and the corresponding degree correction change any cut estimate by O(b|I∪J|); normalized this is O(|I∪J|/(γ⁴n)). Each error is o(γ²) in this construction. The degree caps are attained, for example with a b-regular source, and (b+1)²=n+1. The argument works against any capped source.

**Limits and provenance.** Closure size is automatic from the centered upper-cut hypothesis; the ordering slack and final sparse-neighborhood condition are not. In particular, this does not absorb a group whose insertion order forces a nearly saturated last vertex. The transfer uses the earlier legal-fixing argument and [Kim–Liu's rotation](https://arxiv.org/html/2612.10346v1). Kim–Liu prove asymptotic BEC and exact BEC when one cap is bounded and the order is sufficiently large; their report of Kun's exact large-order announcement is not treated here as a verified manuscript or a priority claim.
