# A growing circular cover: $`o(n^{1/8})`$ circles

Partial result for [Erdős #982](https://www.erdosproblems.com/982), [issue #318](https://github.com/1337isnot1337/solved-conjectures/issues/318). Erdős dot 1; no reservation or priority claim.

**Theorem.** There is an absolute $`c>0`$ such that for all sufficiently large $`n`$, any strictly convex $`n`$-point set covered by at most $`c n^{1/8}`$ circles has a vertex seeing at least $`\lfloor n/2\rfloor`$ distinct distances. There is no restriction on centers, radii or angles. This extends the [fixed-cover proof](arbitrary-fixed-circular-covers.md). It does not impose a small cover requirement on arbitrary convex polygons.

It is enough to exclude a sequence of growing counterexamples with $`J=o(n^{1/8})`$ covering circles: if no absolute $`c`$ worked eventually, for each $`j`$ we could take a counterexample of size at least $`j`$ with $`J\le n^{1/8}/j`$. Merge identical covering circles, partition the vertices among the resulting circles arbitrarily, and write $`m_1,\ldots,m_J`$ for the nonempty sample sizes.

## 1. Sum an asymmetric incidence bound

The [three-circle equal-distance surface](arbitrary-fixed-circular-covers.md) is irreducible and not locally additive for distinct base circles, even when the pin circle is one of those circles. Parametrize each circle by a real Cayley coordinate, choosing each omitted point outside its finite sample. This is a separate rational, locally invertible change in each variable on a dense open set. Clearing denominators and retaining the irreducible equation of the transformed torus surface leaves bounded degree. The absence of a local additive decomposition and of any missing variable is preserved by these separate changes.

Use [Solymosi and Zahl, *Improved Elekes–Szabó type estimates using proximity*, Theorem 1.4](https://arxiv.org/pdf/2211.13294#page=2). For the three sample sizes sorted as $`a\le b\le d`$, the bound is
```math
 O\big((abd)^{4/7}+b\sqrt d\big)
```
with an absolute implicit constant here, because the degree is bounded. The real Cayley coordinates allow this stronger real theorem; the earlier complex incidence bound alone would give a weaker cover exponent.

Let $`I`$ count mixed triples, summing over every pin sample and each distinct pair of base samples. The first term above sums to at most
```math
 O\left(\left(\sum_i m_i^{4/7}\right)^3\right)
 =O(J^{9/7}n^{12/7}).
```
For the second term we can drop the sorting at the cost of summing over which sample supplies each factor. Its total is at most $`O(J(\sum_i m_i)(\sum_i\sqrt{m_i}))=O(J^{3/2}n^{3/2})`$. Therefore for an explicit deterministic upper bound $`U`$ of constant times the sum of these terms, set
```math
 \lambda=\frac{J(U+n)}{n^2}
 =O(J^{16/7}n^{-2/7}+J^{5/2}n^{-1/2}+J/n)=o(1).
```
Each coincidence between two different circle lists at a pin is charged to a mixed triple. This is why the total mixed count bounds the sum of overlap losses, even when several circles share the same distance.

## 2. Discard whole samples that have too few good pins

Set $`D=(n/J)\sqrt\lambda`$ and $`T=(n/J)\lambda^{1/4}`$. We have $`D/T\to0`$, $`JT=o(n)`$, $`T\to\infty`$, and $`U/D=O(n\sqrt\lambda)`$. Call a pin good if its total mixed count is at most $`D`$, and it is not any covering-circle center. The number of other pins is at most $`U/D+J=o(n)`$.

Retain a sample if it has at least $`T`$ vertices and at least 90% of them are good. Samples discarded for size contain fewer than $`JT=o(n)`$ sites in total. Samples discarded for bad-pin proportion contain at most ten times the total number of bad pins, also $`o(n)`$. This whole-sample trimming is important: requiring the global number of bad pins itself to be $`o(n/J)`$ would lose an unnecessary power of $`J`$.

If only one sample is retained, it has $`n-o(n)`$ vertices, and the [large-circle theorem](majority-circle-torsion.md) closes the case. Otherwise work under the counterexample assumption. At every good pin the summed circle-list baselines are at least $`\lfloor n/2\rfloor`$, and overlap losses total at most $`D`$. If a target radial reflection loses $`u`$ sites, the corresponding list gains at least $`\lfloor u/2\rfloor`$ over baseline, whether or not that pin belongs to the sample. Hence each good pin has reflection loss $`O(D)`$ for every sample.

## 3. The period and edit arguments survive the growing cover

For a retained sample of size $`m\ge T`$, the doubled angles of its own good pins generate a difference set $`X`$ with $`|X|\ge0.45m`$. On $`7X`$ the defect is $`O(D)=o(m)`$, uniformly by $`D/T\to0`$. The overlap-sum identity gives $`|7X|\le(1+o(1))m<3|X|`$, and the [three disjoint translates argument](fixed-circular-cover-stability.md) gives $`H=\langle X\rangle=5X`$. Averaging the defect over it rounds the sample to at most two full $`H`$-cosets with $`O(D)`$ total edits, since each coset has size at least $`0.45m`$. A nonzero reflection loss on the rounded core would be at least $`|H|`$, so all good pins preserve each rounded core exactly. Each core coset contains many actual good sites: it loses at most $`O(D)`$ sites to rounding and at most $`0.1m`$ to bad pins.

If any two retained circles have different centers, the [nonconcentric axis argument](two-arbitrary-circles.md) gives at most 22 eligible good core pins per ordered combination of a source angular class and a product of two target classes. There are at most two core cosets per circle, so this is a fixed total bound, contradicting $`T\to\infty`$. The only geometric exception would be a pair of circles each containing the other's center. Then their equal radii and center separation force an angular gap at least $`\pi/3`$ on one of the strictly convex samples, contradicted by the nearly complete regular orbit on each (its angular gaps are $`O((D+1)/m)=o(1)`$).

For concentric retained samples use $`X`$ from the largest retained sample, of size $`m_*`$, to round every retained sample simultaneously, each with $`O(D)`$ edits. Every retained core is nonempty, since its original size is at least $`T\gg D`$. The common period has size at least $`0.45m_*`$. As in the [fixed-cover proof](fixed-circular-cover-stability.md), every good ray lies in one of two cosets modulo the common translation stabilizer of the cores, and every core coset lies on those rays. Indeed the core coset has at least $`0.45m_*`$ sites, and at most $`O(D)+0.1m_*`$ are missing or not good. Two different core circles cannot use the same ray coset: they would share actual rays despite the $`O(D)`$ omissions, while strict convexity and the interior common center forbid two vertices on one ray. Thus exactly two cores survive, two staggered regular $`q`$-gons.

The $`O(JD)=o(n)`$ rounding edits and the $`o(n)`$ discarded sites mean that $`\delta+e=o(n)`$, where $`\delta`$ is the number of holes in these cores and $`e`$ the number of extras. Hence $`q\sim n/2`$. The [two-circle averaging argument](two-arbitrary-circles.md) applies to arbitrary extras, including the discarded samples. It gives a pinned count at least
```math
 q+e-\frac{2\delta+2\binom\delta2+88e+2\binom e2}{q-\delta}.
```
With nonzero edits this exceeds $`n/2`$ for large $`n`$, as $`n=2q-\delta+e`$ and the loss term is $`o(\delta+e)`$. With no edits use the exact two-ring result. This contradicts the counterexample assumption.

## Limits

The covered regime allows the number of circles to grow as a power of $`n`$ rather than being fixed. The bottleneck for this argument is making average mixed loss smaller than the typical retained sample size $`n/J`$; the balanced size calculation produces $`J^{16/7}/n^{2/7}`$. No step shows that a general polygon has a small circular cover. The distinguishing technical source here is the asymmetric real theorem in [Solymosi–Zahl](https://arxiv.org/abs/2211.13294); earlier [Raz–Sharir–de Zeeuw](https://arxiv.org/abs/1504.05012) estimates also suffice for smaller growth. The live entry/discussion still did not load, and no full solution is claimed.
