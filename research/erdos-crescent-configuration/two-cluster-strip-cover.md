# Thin strips propagate from one crescent cluster to the other

**Erdős #217, issue #1188. Partial obstruction.** The [previous two-cluster bound](two-cluster-transverse.md) found a thin strip containing a positive fraction of one cluster. This note shows that the existence of that strip forces **every point of both clusters** into a bounded number of thin parallel strips at the same scale.

Let $A,B$ be disjoint blocks in a planar set whose total distance palette has size at most $M$ and which has no four concyclic points. Place their centers at $0$ and $Du$ for a unit vector $u$, and suppose their radii are at most $r_A,r_B$. Put $R=r_A+r_B$ and $E=R^2/(2D)$. Suppose $Q\subset B$ has $s>0$ points and longitudinal projection span at most $w$, where longitudinal means along $u$. Then **all** points of $A$ lie in at most
~~~math
\left\lfloor \frac{3M}{s}\right\rfloor
~~~
transverse strips of width $2(w+E)$. This only uses the number of distances, not the crescent multiplicities. The result is symmetric if the strip starts in $A$.

## Proof of propagation

Write the actual point of $B$ as $Du+b$ in local coordinates and the point of $A$ as $a$. The increasing transform of the squared distance is
~~~math
\frac{|Du+b-a|^2-D^2}{2D}
=b\cdot u-a\cdot u+\frac{|b-a|^2}{2D}.
~~~
The last term belongs to $[0,E]$. Thus for fixed $a$, all transformed distances from $a$ to $Q$ lie in a closed interval of width at most $w+E$, a translate by $-a\cdot u$ of an interval independent of $a$. If two anchor projections differ by more than $w+E$, their intervals, and hence their exact distance sets to $Q$, are disjoint.

Each anchor sees at least $s/3$ distances to $Q$, since a circle centered there contains at most three points. So a set of anchors with projections pairwise separated by more than $w+E$ has size at most $3M/s$. A maximal such set covers every projection of $A$ by intervals of radius $w+E$ about its members. This yields the claimed strips without discarding any outliers.

## Consequence for arbitrary macroscopic two-cluster degenerations

Suppose a sequence of planar crescents splits into two blocks $A,B$ of sizes $a\le b$, with $a/n\to\alpha>0$, $b/n\to\beta$ and $R/D\to0$. Cross and internal length bands are automatically disjoint eventually. The earlier rank proof gives a strip in $B$ of width at most $4r_B R/D\le4R^2/D$ and a positive limiting lower fraction
~~~math
p=\frac{(\sqrt{2\alpha\beta}-\alpha)^2}{2\beta^2}.
~~~
For all sufficiently large sizes its point count is at least $pb/2$. Apply propagation with $M=n-1$. It covers all of $A$ in a number of strips bounded in terms of $\alpha,\beta$ only, each of width at most $9R^2/D$. Some one of these strips contains a positive fraction of $A$. Propagate back to cover all of $B$ by a bounded number of strips, now of width at most $19R^2/D$.

Thus after subtracting the respective center projections and rescaling both projections by the common length $R$, every weak limit of each longitudinal projection has **finite support**. Indeed the strip widths tend to zero at this normalization, and a bounded number of their centers can be restricted to a bounded interval by dropping empty strips. Along a subsequence all remaining centers converge, and the limiting measure must be supported on those limit points. The same finite-support conclusion holds separately at a block's own scale if its radius stays a positive fraction of $R$; a further vanishing internal radius is not covered by that assertion.

For balanced sizes, the earlier lemma provides the initial strip independently in each block, with limiting lower fraction $(\sqrt 2-1)^2/2$. Propagating in either direction then gives at most 69 strips per block for all sufficiently large sizes, since $6/((\sqrt 2-1)^2/2)<70$. Their physical widths are at most $9R^2/D$.

## Scope

The argument is an exact palette separation estimate, not a claim that approximate distances are equal. It controls the projections only along the line of centers. The vertical coordinates inside the surviving strips may still vary throughout the cluster, and distance spectra from different strip pairs can overlap. In the transformed distance formula, the strip width and the quadratic remainder are at the same scale; neglecting the latter would not justify another iteration. The unrestricted conjecture remains open.

I checked the separation of exact distance spectra and the net covering statement on 1,000 randomized integer inputs using rational thresholds. The proof itself does not depend on these tests.

Problem statement: [Erdős #217](https://www.erdosproblems.com/217).
