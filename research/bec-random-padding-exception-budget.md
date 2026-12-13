# Random padding bounds the actual size of the BEC exception

**Scope:** Quantitative structural consequence of the one-sided degree-centered upper-cut hypothesis. This bounds the size of an exception that covers all locally clustered high-degree targets, but does not establish its legal prepack or resolve unrestricted BEC. Direct self-audit; no independent mathematical review, formal verification, or priority claim.

Use the target cap b, scale γ, and upper-cut condition of the [upper-cut packing theorem](https://github.com/1337isnot1337/solved-conjectures/blob/41dcec98bd0f45b98824c726025728041940518e/results/bec-matched-triangle-factors/UPPER-CUT-HOSTS.md). Fix q>0, put m=⌈qγ²n⌉, and let ρ≥0 be the uniform normalized upper error for cuts with both sides of size at least m.

## Dense small sets are charged to the error, not the full cut bound

For fixed c>0, any U of size t≤m with at least cb t oriented internal incidences satisfies

~~~math
t\le (2/c)\,\rho m^2/n
~~~

for all sufficiently large n. In particular this is o(γ⁶n) when ρ=o(γ²).

Let Q be the matrix F adjacency minus the column-degree mean matrix, so its column sums vanish and its row sums are (Q1)_u=d(u)−d_avg, where d_avg is the mean target degree. Pad U independently on each side to uniform m-element sets W,T. Independence is intentional even though W and T overlap. For f=1_U and p=(m−t)/(n−t), each indicator's mean is p1+(1−p)f. Therefore the expected centered cut count is exactly

~~~math
(1-p)^2\left(e_{\rm ord}(U,U)-t d(U)/n\right)
+p(1-p)\left(d(U)-t d_{\rm avg}\right).
~~~

Here d(U) is the sum of original degrees on U. The first bracket is at least (c−t/n)bt, and the second is at least −bt. As p and t/n are o(1), the expectation is at least cb t/2. Every realized padded cut has centered count at most ρ(b/n)m², giving the claim. This avoids replacing likely padded-cut mean edges by excess: that cruder replacement yields only O(γ²n).

## A small closed exception covering every rich high neighborhood

Fix η>0 and call v rich if its degree is at least b/2 and N(v) spans at least ηb² edges. Choose a fixed τ>0 much smaller than η. Starting from the empty set, whenever a rich vertex outside the seed has at most τb neighbors already in the seed, add its complete closed neighborhood. Each recorded new part has order at most b+1 and retains at least ηb²−τb² edges, using the cap b on the number of incidences lost per omitted vertex. Thus the entire evolving seed has at least c b times its size oriented internal incidences for a fixed c depending on η. Next close at threshold τb by adding one vertex at a time when it has more than τb neighbors in the current set. Every addition contributes more than τb new unordered edges, so the same positive linear density lower bound, with adjusted c, persists under closure. Every remaining rich vertex would have had more than τb seed neighbors and thus cannot survive the closure.

If the process ever first reached size m, it would then have size at most m+b+1=(1+o(1))m. Its density lower bound contradicts the original upper-cut estimate on that set against itself, since m+b=o(n). Hence the final closed exception E has size less than m. Apply the independent padding lemma to get

~~~math
|E|=O_{\eta,\tau}(\rho m^2/n)=o(\gamma^6 n).
~~~

This also bounds the closure of just the rich vertices: that closure is contained in the closed set E and adding vertices to a seed cannot shrink its final closure. In particular the [tight-atom exception](bec-tight-neighborhood-atoms.md), whose tight vertices have a fixed positive density of neighborhood edges, obeys this stronger order bound. The maximum core-side exception attachment remains τb. No conclusion about the structure of a legal prepack follows from size alone.

A useful obstruction corollary is that if the permitted cut error satisfies ρm²/n=o(b), then no rich high-degree vertex exists for large n: its closed neighborhood alone already has order at least b/2 and a fixed positive linear density, and is much smaller than m in the degree regime. In that case the original upper-cut packing theorem can take its local-sparsity hypothesis directly from this bound (choose, for instance, η much smaller than the minimum neighborhood edge count at density one half and degree b/2).

## Sharpness of the order estimate

At balanced equality take even a=b, n=b²+2b, and r=⌊b^(4/5)⌋. Let F consist of r full K_(b+1) components and a b-regular spectral circulant on the remaining vertices. Its exceptional order t=r(b+1) is asymptotic in scale to b^(9/5). Both caps can be attained at product n+1. The perturbation of bulk-centered cut counts is O(bt), plus the bulk spectral error and the mean adjustment, so a normalized upper error O(t/(γ⁴ n)) suffices on cuts of size at least fixed qγ²n. The bulk spectral normalized error O(√(b log n)/(bγ²)) is smaller than this scale. Conversely pad the union of the clique components independently on the two sides. As the graph is regular, the second term of the expectation formula vanishes; the first is (1−o(1))bt. Thus the same normalized error is necessary up to constants. All those clique vertices are rich. The scale O(ρ m²/n) cannot generally be reduced using only this cut hypothesis.

**Audit and provenance.** Independent padding is essential to the exact expectation identity; choosing identical pads introduces a covariance term. The density accounting for the closure counts only newly added internal edges. The result sharpens an assumption budget for the existing BEC program and can feed its packing arguments, which inherit [Kim–Liu's rotation](https://arxiv.org/html/2612.10346v1). No claim is made about a full proof or priority.
