# Vanishing distance-to-offset decoding error is impossible near the floor

**Partial result** for [Erdős–Davies #657](https://www.erdosproblems.com/657), [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This finishes the obstruction in the [noisy decoder model](noisy-offset-decoder.md). It does not construct such a decoder for the unrestricted conjecture.

**Theorem.** Suppose isosceles-free planar sets with $`n\to\infty`$ are assigned to sites on a unit circle, with maximum fit error $`o(\mathop{\mathrm{diam}} A)`$, and each exact squared length is assigned one unsigned site offset. If the assignment is correct on $`1-o(1)`$ of all ordered pairs, then $`\Delta/n`$ cannot tend to one. There is no minimum site spacing, occupancy bound, or assumption that any nominal chord bands are disjoint. Every label may have aliases.

Suppose otherwise. By the [noisy decoder theorem](noisy-offset-decoder.md), delete $`o(n)`$ points so that the centers are a density-one subset of a regular $`N`$-gon with $`N\to\infty`$, populations $`m+o(m)`$ uniformly, and every pin has $`o(Nm)`$ errors uniformly. The palette deficit remains $`o(Nm)`$. In particular for all but $`o(N)`$ unsigned bulk offsets, the decoded palette $`\mathcal L_k`$ has size at most $`2m+o(m)`$; for each pin at all but $`o(N)`$ offsets its true row has both partners and $`o(m)`$ errors. The exceptional shift bound is uniform in the pin. These conclusions follow from the one-reference-pin ledger and partitioning the outgoing errors by true offset; choose the thresholds slowly enough for all uses below.

If $`m`$ is bounded on a subsequence, choose one arbitrary pin from each occupied site. Each selected pin has only $`o(N)`$ erroneous partners even in the full set, so all but $`o(N^2)`$ ordered pairs of the selection decode correctly. The selected angular labels are injective. All correctly decoded pairs occupy $`O(N)`$ (directed offset, length) cells because there are $`O(N)`$ lengths, with at most two directed offsets per decoded length. This contradicts [group-offset dispersion](annular-packing.md#dispersion-with-group-labels-and-partial-translations). We therefore take $`m\to\infty`$.

## 1. Uniformly bounded row moments at the true site scale

Let $`h>0`$ be the maximum site diameter. The [centroid alignment lemma](noisy-centroid-alignment.md) supplies a similarity of the original unit grid whose sites are within $`O(h)`$ of *all* points in their assigned clusters. Apply its inverse and relabel the actual $`h`$; then the sites are $`w_i`$, unit regular vertices, and all points at site $`i`$ are $`w_i+O(h)`$. The original small absolute fit ensures $`h=o(1)`$.

For every unsigned $`k`$ and full true row at site $`i`$ (all distances from one pin to the two partner sites), the normalized list
```math
 \frac{|p-q|^2-(2-2\cos\alpha)}{h},\qquad \alpha=2\pi k/N,
```
is bounded by an absolute constant. At a good palette shift the rows whose outgoing errors are $`o(m)`$ both have $`2m-o(m)`$ correct labels in $`\mathcal L_k`$; hence any two such full rows have all but $`o(m)`$ entries in common, apart from differences of their respective sizes $`o(m)`$. Therefore their normalized first and second moments agree to $`o(1)`$: cancel common labels before bounding the remaining values, and handle the normalization discrepancy $`o(m)/m`$ using boundedness. One fixed reference pin has a good full row at all but $`o(N)`$ bulk shifts; use its moments to fix a common comparison at each such shift.

Using the uniform per-pin exceptional count and averaging over pins at any fixed occupied site, at all but $`o(N)`$ shifts all but $`o(m)`$ of its pins have a good row. This is uniform over sites. By another averaging, at all but $`o(N)`$ shifts all but $`o(N)`$ sites have that property. These two statements do not imply a bound on errors along a diagonal of pairs $`(i,k)`$; no such bound is used below. When needed, omit endpoint regions slowly enough to obtain a good set of signed shifts of density one, while using fixed cutoffs first for every bulk calculation.

## 2. A two-phase reference, with only a density-one centroid fit required

For site centroids use normalized displacement coordinates about $`w_i`$, filling by zero at holes. The exact row linearization followed by the average over the pins of a good site yields the [pooled first-moment operator](global-centroid-spectrum.md#2-coercivity-of-the-discrete-fourier-multipliers) on those coordinates. All errors are $`o(1)`$ in the normalized units: the quadratic term is $`O(h)`$, the two partner sizes are $`m+o(m)`$, and only $`o(m)`$ bounded pins are bad in a good site-shift pair. After subtracting the mean over sites at a good shift, the result is $`o(1)`$ on the good sites and $`O(1)`$ everywhere. The exceptional row-shift pairs have density zero. Thus normalized squared operator error is $`o(1)`$, and Fourier coercivity fits the centroid arrays in normalized $`\ell^2`$ to the translation, radius, angle and alternating-tangent modes. Absorbing those modes by exact translations and rotations and a common rescaling gives a model
```math
 b_i=u+r\,v_i,\qquad
 v_i=e^{\mathrm{i}\theta_{P(i)}}w_i ,
```
with one phase for odd $`N`$, and phases by parity for even $`N`$, such that the actual centroid error is $`o(h)`$ on a density-one set $`J`$ of occupied sites, uniformly there. The original displacement of the model is $`O(h)`$ everywhere, so all point errors relative to it are still $`O(h)`$. Do not yet discard the exceptional sites: a site of diameter $`h`$ might be among them.

Use only even shifts if $`N`$ is even, and all shifts otherwise; hence each allowed shift preserves phase. Its exact reference squared chord is $`r^2(2-2\cos\alpha)`$ for every site. For a pin $`p`$ at site $`i`$ let $`x(p),z(p)`$ denote the radial and tangential coordinates of $`(p-b_i)/h`$ in the frame $`v_i,J_0v_i`$, where $`J_0`$ is rotation by $`+\pi/2`$. They are uniformly bounded. The normalized chord expansion, now centered at the two-phase baseline, is
```math
 2r\big[(1-\cos\alpha)(x(p)+x(q))\ \pm\ \sin\alpha(z(q)-z(p))\big]+O(h)
```
for a receiver $`q`$ in branch $`\pm k`$. All good-row moment comparisons in Section 1 are still valid, since changing the common origin of the normalized values costs a uniformly bounded additive adjustment.

At each globally good allowed shift, find a site in $`J`$ with both partners in $`J`$ and all but $`o(m)`$ pins good. There are $`N-o(N)`$ candidates. Average their full rows' first moments over that cluster. The site and partner mean coordinates are $`o(1)`$, so the common first moment is $`o(1)`$. Now for any fixed pin $`p`$, choose such a shift in a fixed bulk interval with both partners in $`J`$, with a good row at $`p`$. The sign terms cancel the pin's own tangent coordinate, and the receiver means are $`o(1)`$. The common first moment gives $`2r(1-\cos\alpha)x(p)=o(1)`$. Therefore
```math
 x(p)=o(1)\quad\text{uniformly over all retained pins, including exceptional sites.}
```

## 3. Squared tangents synchronize without using diagonal families of rows

For a site $`i`$ put $`M_i=\mathop{\mathrm{avg}}_{p\in A_i} z(p)^2`$, and fill by zero at holes. At a good row of an allowed bulk shift whose partners lie in $`J`$, the radial terms are negligible and the mean tangent coordinates of both partners are $`o(1)`$; expansion of the normalized second moment gives
```math
 z(p)^2+(M_{i+k}+M_{i-k})/2=B_k+o(1),
 \tag{1}
```
after division by $`4r^2\sin^2\alpha`$. Here $`B_k`$ is common to the shift by cancellation of the exact labels. The estimate is uniform on fixed bulk angle intervals. By choosing endpoint cutoffs tending to zero slowly enough it persists with error $`o(1)`$ for a set of allowed signed shifts of relative density one.

For each globally good allowed $`k`$, average (1) over good pins at good sites whose partners lie in $`J`$. Boundedness permits restoring the missing $`o(N)`$ sites and $`o(m)`$ pins per good site, giving $`B_k=2\bar M+o(1)`$, where $`\bar M`$ is the full site average. Fix **any one pin** $`p`$ at $`i`$ and average (1) in $`k`$ instead. Only $`o(N)`$ shifts are excluded by its own outgoing error or the need for partners in $`J`$, or by the preceding global restrictions. For odd $`N`$, $`i+k`$ ranges uniformly across the whole grid; for even $`N`$, the allowed shifts range uniformly across $`i`$'s parity. Thus
```math
 z(p)^2+\bar M_{P(i)}=2\bar M+o(1).
```
The parity average in the odd case means $`\bar M`$. For even $`N`$, average this identity over pins within each occupied site and then over sites of one parity; holes have density zero and all values are bounded. This gives $`2\bar M_P=2\bar M+o(1)`$ in each parity. It follows in either case that $`z(p)^2=\bar M+o(1)`$ uniformly over every pin.

Let $`\lambda=\sqrt{\bar M}`$. It is bounded away from zero: the two diameter pins at a maximum site have tangential separation $`1-o(1)`$ in the rescaled coordinates, since their radial coordinates are $`o(1)`$. Thus $`z(p)`$ is uniformly within $`o(1)`$ of either $`+\lambda`$ or $`-\lambda`$. At each site in $`J`$ the mean tangent is $`o(1)`$, so both sign parts there have populations $`m/2+o(m)`$ and diameters $`o(h)`$.

## 4. Exact extreme-palette cancellation at the smaller scale

Let $`h'>0`$ be the largest diameter among the sign parts of sites in $`J`$; it is positive because $`m\to\infty`$. Take pins $`p,p'`$ realizing it in the same sign part of one site. Choose an allowed shift $`k`$ in a fixed bulk angle interval with both partners in $`J`$, whose decoded palette is at most $`2m+o(m)`$, with only $`o(m)`$ outgoing errors to the true partners for each pin. There are $`\gg N`$ such choices by the uniform pin error bound and density-one $`J`$.

The two full pooled rows split into three disjoint ranges in squared units. Their common baseline is the model chord: the centered, normalized deviations are $`o(1)`$ for same-sign receivers, and lie $`o(1)`$ from the two opposite values $`\pm4r\lambda\sin\alpha`$ for opposite-sign receivers. This holds for both pins by the previous uniform radial and tangent bounds. From $`p`$ alone there are $`m+o(m)`$ labels in the middle and $`m/2+o(m)`$ in each extreme, even after excluding the $`o(m)`$ decoding errors. Subtracting the counts in the other two ranges from the full decoded palette bound shows that each extreme contains at most $`m/2+o(m)`$ globally decoded labels. There can be others outside those ranges, which only strengthen this upper bound.

Compare the full rows of $`p,p'`$ separately to each opposite-sign receiver part. They share all but $`o(m)`$ labels in the corresponding extreme. Their actual squared range for that receiver is $`O(h')`$, not merely $`O(h)`$, because both the pin part and the receiver part have diameter at most $`h'`$. Cancel their common labels, subtract a common origin, and conclude that the full means into each partner sign part differ by $`o(h')`$. The two squared-distance centroid identities give
```math
 |(p-p')\cdot(p+p'-2a_\pm)|=o(h'),
```
where $`a_\pm`$ are the actual opposite-sign receiver centroids. At the fixed bulk cutoffs the two vectors are uniformly transverse (the original absolute fit was $`o(1)`$). This forces $`|p-p'|=o(h')`$, a contradiction. The proof never demands a shift at which all pins are well decoded, and never identifies close values as exact matches.

**Scope.** In any unrestricted near-floor sequence a circle-fit coding of the stated type, if one is supplied, must retain nonvanishing Bayes error: a most common offset for each length cannot account for all but a vanishing fraction of ordered pairs. The proof neither produces a coding with small error from the near-floor geometry nor handles general $`\Delta=O(n)`$ with ratio bounded away from one.
