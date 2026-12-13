# A reciprocal reserve budget for exact BEC prepacking

**Scope:** Structured exact-product BEC theorem for arbitrary capped source. The exceptional graph may have growing chromatic number, linked dense parts, and individual greedy pools much smaller than the exceptional set. Direct written self-audit; no independent mathematical review, formal verification, priority claim, or unrestricted resolution.

## Criterion

Use the degree regime, original-target centered upper-cut condition, final sparse-neighborhood hypothesis, and core-side attachment cap of the [weighted transfer](bec-weighted-core-interface.md). Let the exceptional set E have size t=o(γ²n) and list its targets as v_1,…,v_t. Write d_i for the number of target neighbors of v_i among v_1,…,v_(i−1). For each slot let

~~~math
L_i=n-i+1-a d_i .
~~~

Suppose every L_i is positive and

~~~math
\sum_{i=1}^t \min(1,a/L_i)=o(a).
~~~

Then H and F pack for sufficiently large n at the exact product threshold. One may replace the little-o condition by the sum being at most σa/[2(e−1)], for the sufficiently small σ of the weighted transfer. There is no bounded chromatic number hypothesis. In contrast to using the smallest L_i for every slot, the sum charges each pressure peak only when encountered.

## Proof

Augment the source within cap a. At step i delete the i−1 already chosen labels, then delete source neighbors of labels used at the d_i earlier target neighbors. At most a d_i further labels are removed, so the legal pool contains at least L_i. Choose uniformly from that pool. The process never aborts and every target edge of F[E] is checked at its later endpoint.

For a fixed source vertex x let X_i indicate selection of one of its source neighbors at step i. Conditional on the entire history, Pr[X_i=1]≤p_i=min(1,a/L_i), regardless of any overlap between the sets removed to form different pools. Thus

~~~math
\mathbb E\exp\!\left(\sum_i X_i\right)
\le \prod_i(1+(e-1)p_i)
\le \exp\!\left((e-1)\sum_i p_i\right).
~~~

The stated budget makes Pr[Σ_i X_i>σa] at most exp(−σa/2) for large n, and the union bound over all n rows tends to zero since a≥log^14 n. The same realized prepack is legal in every row and gives all weighted source rows load at most bΣ_i X_i≤σab, even if individual exceptional targets have attachment degree b. All other hypotheses are those of the weighted transfer, which therefore supplies the full packing. No independence of the target slots or candidate sets was assumed.

## Exact equality: many pressure peaks in a connected high-chromatic exception

Let even a=b, n=b²+2b, r=⌊√b⌋, and m=b−r. Take r target cliques of order m, linked in a path by a full matching between each successive pair. The exceptional set has size rm. Order cliques along the path and slots within each clique arbitrarily. For slot z∈{1,…,m} of clique j, d_i≤z since there are z−1 earlier vertices in its own clique and at most one earlier external neighbor. Therefore

~~~math
L_i \ge r^2+2b+1 +(r-j)m+(b+1)(m-z).
~~~

In the last clique, at its last slot, equality holds and L_i=Θ(b). The worst-slot bound t·min(1,a/L_min) is therefore Θ(rb), much larger than a=b. In contrast the reciprocal budget is at most

~~~math
\sum_{j=1}^{r}\sum_{u=0}^{m-1}\frac{1}{2+u}
=O(r\log b)=o(b).
~~~

The exceptional induced graph is connected and has chromatic number at least m. Many steps in each clique see nearly b earlier neighbors. Thus a uniform constant insertion-slack hypothesis cannot apply in any ordering: in any order the last vertex of a clique has at least m−1 earlier neighbors in that clique.

Attach each exceptional vertex to the core with exactly its degree deficit up to b, using consecutive cyclic slots in the core, carrying the starting point between vertices. Each demand is at most r+1, and the maximum core attachment degree is O(r²/b)=O(1), since the ordered total demand is O(r²b) and the core has order asymptotic to b². Put a regular spectral circulant on the core of degree the largest even integer at most b minus that maximum attachment degree. Every core neighborhood is sparse, and all exceptional targets have degree b. The core spectral error is O(√(b log n)/(bγ²)); zero extension changes the relative mean by O(|E|/n), and the exceptional edges and degree correction cost O(|E|/(γ⁴n)) in the normalized cut. All are o(γ²). The exact product n+1 is attained with a b-regular source, although the proof works against any capped source.

**Limits and provenance.** The reciprocal condition is a sufficient certificate for an explicit order. It does not handle every legal prepack, or any order with a nonpositive raw pool bound. The completion uses the earlier weighted legal-board argument and [Kim–Liu's rotation](https://arxiv.org/html/2612.10346v1). Their asymptotic and bounded-cap results and the historical Kun announcement do not supply a verified unrestricted exact resolution.
