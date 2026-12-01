# Four nearly balanced clouds require a triple cross-profile coincidence

**Erdős #217, issue #1188. Partial obstruction.** In the two-by-two fine-cloud model, a single shared-endpoint coincidence cannot survive the multiplicity histogram. Combined with the [matching-band obstruction](four-cloud-matching-bands.md), this leaves only a triple coincidence.

Suppose two widely separated coarse clusters are each contained in one thin strip, with two fine clouds on each side as in the [second-order profile calculation](second-order-strip-profiles.md). The normalized fine-cloud profiles converge uniformly to $A_1,A_2,B_1,B_2$. On each side the two transverse coordinates differ, and the two absolute transverse gaps are unequal between sides. Suppose the size of each cloud differs from $m=n/4$ by at most $0.15m$. Along an unbounded sequence of crescents with this geometry, exactly three of the four limiting cross profiles
~~~math
F_{ij}=2(X_{B_j}-X_{A_i})+(Y_{B_j}-Y_{A_i})^2
~~~
must be equal. The same conclusion holds if $o(n)$ outliers need to be discarded for the uniform fine-cloud convergence.

## Rank cap for bands with a common endpoint

A cross distance confined to block pairs all incident to one block of size $s$ has multiplicity at most $3s$. Each edge has an endpoint in that block, and a circle about a fixed point contains at most three neighbors. In a four-cloud configuration as above, if **every** cross band has such a common block, all cross ranks are at most $3(1.15)m=3.45m$. There is only one distance of each rank, so the sum of these ranks is at most
~~~math
(3.45m)(3.45m+1)/2=5.95125m^2+1.725m.
~~~
On the other hand the four blocks have at least $5.955m^2$ cross edges. Indeed, the count is $(n^2-\sum_i s_i^2)/2$, and expanding the four sizes about $m$ gives $\sum_i s_i^2\le4m^2+4(0.15m)^2$. The bounds contradict one another for $m>460$, with no computation. This rank cap only assumes common endpoints; a band need not be exclusive to one block pair.

For $o(n)$ outliers keep only good-good edges and put unassigned points into the four blocks arbitrarily, which changes the quadratic estimates only by $o(n^2)$. Total lost edges are $o(n^2)$. Choose $\theta_n\to0$ slowly enough that the number of ranks losing more than $\theta_n n$ edges is $o(n)$, and drop those entire ranks. Their lost contribution is still $o(n^2)$. In every other cross band with a common endpoint the original rank is at most $3.45m+o(n)$. Summing the **original** ranks now gives the same contradiction with a positive quadratic gap.

## Applying the cap and the geometric matching result

The shorter distances between fine clouds on the same coarse side are in two separate exclusive bands, because their limiting transverse gaps differ. The within-cloud distances occupy a still shorter band. The much longer distances between the two coarse sides separate into bands indexed by the distinct $F_{ij}$ values: a common limit allows overlaps, and distinct limits prohibit them.

If there is no equal pair in a row or column of $F$, the bands are matchings. The prior four-cloud result excludes this, including its outlier version since $0.15<1/4$. Thus some row or column has equal entries. If there is no triple coincidence, there cannot also be equal entries on a diagonal: each diagonal meets the equal row or column in one entry, and imposing both equalities would tie three entries. In the absence of a diagonal or a triple, every long band is a singleton or a pair of edges sharing one block. (The two short cross bands are exclusive.) The common-endpoint rank cap then gives the second contradiction. Hence at least three entries coincide. All four cannot coincide, by the identity
~~~math
F_{11}+F_{22}-F_{12}-F_{21}
=-2(Y_{A_1}-Y_{A_2})(Y_{B_1}-Y_{B_2})\ne 0.
~~~

In particular the surviving long-band template is a three-edge path of cloud pairs and a single exclusive long pair. For example, after relabeling, a surviving template can have $F_{11}=F_{12}=F_{21}$ with $F_{22}$ different. This is algebraically possible: take $A_1=(0,0)$, $A_2=(1/2,1)$, $B_1=(0,0)$ and $B_2=(-2,2)$ in their respective profile coordinates. The matrix entries then are $0,0,0,-4$. This is a profile calculation, not a crescent construction.

The remaining triple-tie band permits bases spanning two clouds. The matching proof does not control those bases. Neither this remaining band nor arbitrary planar configurations have been excluded; [Erdős #217](https://www.erdosproblems.com/217) remains open.
