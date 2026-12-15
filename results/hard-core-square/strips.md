# A sign obstruction after grouping by size and closed neighborhood

Use the [same-field pair of samples](README.md). For an even site write $A=e^{s+h}$ for its activity and for an odd site write $B=e^{s-h}$, with $h>0$. In this note $B$ denotes the odd activity. Let $Z_H(A,B)$ be the independent-set partition function of an induced vertex set $H$, and write $Z$ for the full partition function.

**Proposition.** For every $A>B>0$ there are arbitrarily large closed neighborhoods $S$ on sufficiently large even square tori with the following property. Group all possible components of the symmetric difference by the two requirements

* the closed neighborhood is $S$ or its translate by one horizontal step,
* the component has a specified size $k$.

For every attainable $k$, the expected sum of $k\delta$ from that group is strictly negative. The same conclusion holds upon summing over all translates. The shapes fit in five consecutive rows.

This obstructs proving $\partial_s m\ge0$ by proving nonnegativity in each such group. The groups in this construction eventually fall under the thin-component estimate of the [main note](README.md).

## Probability of a component

For a fixed connected set $C$ write $S=N[C]$ for its closed neighborhood, $H=V(G)\setminus S$, and put $k=|C|$, $\delta=M(C)$. If $C$ is a component, every vertex just outside $C$ adjacent to it must be vacant in both samples. It cannot be occupied in both because it touches a disagreement, or in just one because it would belong to $C$. The samples on $H$ are unrestricted. Summing the two orientations gives exactly

```math
 \mathbb P(C\text{ is a component})=
 2e^{sk}\cosh(h\delta) Z_H(A,B)^2/Z^2.
```

An odd translation reverses $\delta$ and exchanges $A,B$ in the exterior partition function. Hence to get a negative paired sum at size $k$ it suffices that

```math
 Z_H(A,B)>Z_H(B,A),\qquad
 \sum_{N[C]=S,\ |C|=k} \delta\cosh(h\delta)\lt 0,
```

where only connected sets are included.

## Designing the exterior

Choose positive integers $p,r$ with $p$ to be specified. Let $W=(6p+2)r+6$. Inside a torus of even side at least $W+8$, put $`Q=\{0,\ldots,W-1\}\times\{0,\ldots,4\}`$ with $(0,0)$ even. In row 2, use the segment from column 2 through column $W-3$ to lay out the following disjoint paths in order, leaving one gap site between consecutive paths.

1. Use $pr$ paths on three vertices each.
2. Use one path on two vertices.
3. Use $(p+1)r$ single vertices.

The paths and $(2p+1)r$ gaps fill the segment exactly. Call the union of the paths $U$ and take $S=N[Q]\setminus U$. The exterior is the disjoint union of $U$ and the region outside $N[Q]$. The latter region has an activity-exchanging reflection $x\mapsto W-1-x$. The two-vertex path also gives a symmetric factor. The three-vertex paths have even endpoints, and the singletons are odd. Consequently

```math
 \frac{Z_H(A,B)}{Z_H(B,A)}
 =\left[\left(\frac{(1+A)^2+B}{(1+B)^2+A}\right)^p
        \left(\frac{1+B}{1+A}\right)^{p+1}\right]^r .
```

The bracket exceeds one for all sufficiently large $p$, since

```math
 ((1+A)^2+B)(1+B)-((1+B)^2+A)(1+A)=(A-B)AB>0 .
```

The choice $p=3$ works for all sufficiently small positive fields at any fixed $\lambda=e^s>(3+\sqrt{17})/4$. Indeed the derivative at zero of the log bracket is

```math
 \frac{2\lambda}{1+\lambda}
 \left(\frac{p\lambda^2}{1+3\lambda+\lambda^2}-1\right).
```

The sign obstruction therefore extends to fields tending to zero on the activity range between the known uniqueness and coexistence bounds.

## All shapes with that neighborhood

A set with closed neighborhood $S$ lies in $Q$, since every outside vertex in $S$ has a neighbor outside $N[Q]$. Every perimeter site of $Q$ is forced into $C$ by a site one step outward which has no other neighbor in $Q$. The perimeter is connected and parity balanced.

No site in the closed neighborhood of $U$ may belong to $C$. After fixing the perimeter this leaves precisely the following choices.

* At each gap column choose a nonempty subset of its two sites in rows 1 and 3. At least one is needed to cover the gap site in row 2. Both carry the sign opposite to the gap.
* At columns 1 and $W-2$ the four sites in rows 1 and 3 are optional independently, two of each sign.

Indeed the remaining middle-row sites outside the perimeter all lie in or next to $U$. All allowed extra sites touch the perimeter. These conditions are sufficient for connectivity and for $N[C]=S$ since the perimeter already covers all sites required except the gaps.

Across the middle segment the total sign is zero, and the sites of $U$ have total sign $-r$. Hence the sum of the signs of the gap **choices**, one sign per column, is $-r$.

At fixed attainable $k$, sample the choices uniformly subject to this size. The counts chosen at the gaps, each either one or two, are exchangeable. Complementing every sign in the list of gap signs and exchanging the plus and minus optional sites would negate the law of $\delta$. Equivalently, by exchangeability one can flip just $r$ negative gap signs to positive to achieve that negated law, leaving the optional signs unchanged. Under this coupling the new imbalance is at least $\delta+2r$. The function $u\mapsto u\cosh(hu)$ is odd and strictly increasing. Its mean is thus strictly less than its own negative. This proves the second required inequality at every size, and hence the proposition. All even translates give the same sum and all odd translates the opposite orientation with the exchanged exterior weights.

## The sign survives the positive field derivative on these groups

For fixed $s$ choose $p$ with the displayed log derivative strictly positive. Take $h\downarrow0$ and $r=\lceil1/h\rceil$. The exterior ratio stays bounded away from one. The shapes still fit on the tori of the [field path](README.md), since there $1/h\le\sqrt n$.

In the uniform law at each fixed size we also have

```math
 \mathbb E[\delta\cosh(h\delta)]\le -r\,\mathbb E[\cosh(h\delta)].
```

To see this, use the same coupling with the negated law. For any realized $u=\delta$ and coupled value $v\ge u+2r$, we need

```math
 v\cosh(hv)-u\cosh(hu)\ge r(\cosh(hv)+\cosh(hu)).
```

Subtracting the right side gives $(v-r)\cosh(hv)-(u+r)\cosh(hu)$. If the two coefficients straddle zero this is nonnegative. If both are positive then $|v|\ge|u|$, and if both are negative then $|v|\le|u|$. These cases also give the inequality. Average and use the negated marginal.

Thus in the paired group the probability-weighted mean imbalance is at most

```math
 -r\,\frac{Z_H(A,B)^2-Z_H(B,A)^2}{Z_H(A,B)^2+Z_H(B,A)^2}.
```

Since $k=O_p(r)$ and $h'=h\log(1/h)=o(1)$, even the paired sum with score $k(\delta+h'k)$ remains strictly negative for small fields. The magnitude cutoff alone would not remove any nonzero signed score, because $k\ge 2W$, whereas $L=O(\log(1/h))$ by the lower bound on $m$. This last observation concerns the group sign. It gives no lower bound on the probability of such a group.
