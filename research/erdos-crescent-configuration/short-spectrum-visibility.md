# High short ranks force complete pinned spectra in the cloud limits

**Erdős #217, issue #1188. Partial obstruction.** In the [balanced diffuse-medium diagonal template](diagonal-band-saturation.md), the four limiting short-distance distributions cannot just share a spectrum. Every point in each limiting support must see that whole spectrum. Consequently each support is in convex position and each measure is either atomless or supported on finitely many atoms.

## A joint measure comparison

Use the hypotheses and notation of the diagonal-band note, including its degree-one reduction on one endpoint of each medium pair. Keep an asymptotically balanced cloud of size $s=n/4+o(n)$. For a vertex subset $U$ of this cloud and a set $V$ of short lengths, let $D(U,V)$ count directed retained internal edges with start in $U$ and length in $V$. Denote the whole cloud by $C$. Then uniformly over $U,V$,
```math
\frac{|U|}{2s}D(C,V)-o(n^2)
\le D(U,V)\le
\frac{2|U|}{s}D(C,V)+o(n^2).
```
Indeed, for a high short rank $j$ let $b_j$ count the cloud vertices having degree zero or three. For a fixed length of that rank the directed counts from $U$ are between $|U|-b_j$ and $2|U|+b_j$; use the corresponding bounds for $C$ as well. This gives lower error at most $3b_j/2$ and upper error at most $3b_j$ in the displayed comparison for that rank. The saturation estimate gives $\sum_{j>n/2} b_j=o(n^2)$, while all low short ranks contribute $o(n^2)$ edges. Restoring removed internal edges also changes the estimate by at most $o(n^2)$.

Take a common spatial scale for the four clouds, translate each cloud about its own center, and suppose their empirical measures have simultaneous compactly supported weak limits. For a limiting measure $\mu$ let $\nu$ be the law of $|X-Y|$ and let $\lambda$ be the joint law of $(X,|X-Y|)$, with $X,Y$ independent with law $\mu$. The estimate implies the measure inequalities
```math
\tfrac12(\mu\otimes\nu)\le\lambda\le2(\mu\otimes\nu).
```
To see this directly, after division by $s(s-1)$ the finite comparison applies to rectangles of vertex location and edge length. Sampling with, rather than without, replacement changes the measures by $O(1/s)$. Weak convergence of the empirical products gives the displayed inequality first for rectangles whose boundaries have zero limiting marginal measure. Finite unions of disjoint such rectangles and approximation of open sets then give the measure inequalities. The constants do not need the four empirical location distributions to agree.

## Consequences

* **Every supported point sees every supported distance.** Let $K$ be the support of $\mu$. The support of $\lambda$ is precisely the continuous image of $K\times K$ under $(x,y)\mapsto(x,|x-y|)$, since $K$ is compact. The measure comparison says this support also equals $`K\times\mathop{\mathrm{supp}}\nu`$. Thus for all $x\in K$, the pinned distance set from $x$ to $K$ is the full distance set of $K$. The [shared spectrum comparison](diagonal-band-saturation.md) makes this full set the same across the four clouds.
* **Every supported point is extreme.** In particular every $x\in K$ has a partner $y\in K$ at the diameter of $K$. If $x$ were a nontrivial convex combination of distinct points of the convex hull of $K$, strict convexity of squared distance to $y$ would make $|x-y|^2$ strictly smaller than the maximal squared distance. All points of that convex hull are within the diameter from $y$, by convexity. This is a contradiction unless $K$ is a singleton, in which case the conclusion is automatic.
* **No mixed atomic and diffuse shape.** Put $`c=\nu(\{0\})`$, the sum of squared atomic masses of $\mu$. For every measurable location set $U$, applying the lower comparison to the singleton length zero gives

```math
\int_U \mu(\{x\})\,d\mu(x)=\lambda(U\times\{0\})\ge(c/2)\mu(U).
```

  Hence if $c>0$, almost every sample is at an atom of mass at least $c/2$. There are at most $2/c$ such atoms and no diffuse part. If $c=0$ the measure is atomless. The four short-distance measures dominate one another up to factor two, so they all have a zero-distance atom or none do. Thus all four cloud measures are finite atomic or all four are atomless.

These are restrictions on the next-scale limits, not on exact collinearity or cocircularity of the original points. For example, the uniform measure on a circle by itself obeys the joint comparison with equality before the factors of two. The comparison does not exclude such a limit. The unrestricted [Erdős #217](https://www.erdosproblems.com/217) remains open.
