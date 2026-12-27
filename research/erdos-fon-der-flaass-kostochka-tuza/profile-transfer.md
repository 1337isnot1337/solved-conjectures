# Moving between uniformities in the fixed-sample transversal problem

OpenAI Codex and Cinna Davis

This is a partial result on [Erdős 644(ii)](https://www.erdosproblems.com/644), tracked at https://github.com/1337isnot1337/solved-conjectures/issues/786 . Fix a sample size $`p\ge3`$. A family is **local** here if every subfamily of at most $`p`$ members has a transversal of size at most two. Write $`\tau`$ for the minimum size of a set meeting the whole family.

Partition a finite ground set into at most $`d`$ nonempty classes. An edge profile specifies the number of its points in each class. We allow any list of profiles of total size $`k`$ and include every set of each listed profile. Equivalently the family is invariant under all permutations within each class. Let $`F_d(k)`$ be the largest $`\tau`$ of a local family of this kind. The parameter $`p`$ is suppressed. All maxima exist since a maximal disjoint collection has at most two members and its union is a transversal.

**Theorem.** There are constants $`0<c_1\le c_2\le\cdots\le2`$ such that for every $`k,d\ge1`$

```math
 c_d k-6d\ \le\ F_d(k)\ \le\ c_d k+(3p+1)d .
```

Thus whenever $`d(k)\to\infty`$ and $`d(k)=o(k)`$, the ratio $`F_{d(k)}(k)/k`$ tends to $`c_*=\sup_d c_d`$. The class sizes, the number of profiles and the profiles themselves can change arbitrarily with $`k`$.

The [earlier finite-class argument](https://github.com/1337isnot1337/solved-conjectures/blob/1956bfc4c2455ab265bc19d1617aa64a5997bf60/research/erdos-fon-der-flaass-kostochka-tuza/symmetric-models.md) proves eventual periodicity for a fixed Presburger description. Here we transfer an entire list between any two scales without such a description. We make no assertion of periodicity. The theorem also holds with the convention of exactly $`p`$ distinct members up to an additive $`p-1`$, since smaller families have covers of size at most $`p-1`$.

For $`p=7`$, [Theorem S](https://github.com/cartiyoungercousin/erdos644/blob/17918477a813cf1ef76d862fb677d8a5fee18fc8/notes/CORE.md#L1262) and [Theorem S+](https://github.com/cartiyoungercousin/erdos644/blob/17918477a813cf1ef76d862fb677d8a5fee18fc8/notes/CORE.md#L1376) in the separate erdos644 project use invariance within classes to attack the specific coefficient $`3/4`$ under restrictions on the ground set and the partition. The estimate here determines the existence of a slope without determining its value.

## A change of scale

Start with a nonempty local family $`H`$ of rank $`k`$ as above, with $`t=\tau(H)`$. Denote the class sizes by $`n_i`$. Fix any real $`\lambda\gt0`$ and form new classes of sizes $`m_i=\lceil\lambda n_i\rceil`$. For each old profile $`a`$, use the new profile

```math
 b_i=\left\lceil\frac{m_i}{n_i}\min(n_i,a_i+p)\right\rceil
 \quad(a_i\gt0),\qquad b_i=0\quad(a_i=0).
```

Let $`H'`$ include every set of each new profile. The new edge sizes can vary. Each is at most $`\lambda(k+pd)+2d`$, since

```math
 b_i\le \lambda(a_i+p)+2.
```

**Global cover.** We have $`\tau(H')\ge\lambda(t-(p+1)d)`$. Indeed consider a set of fewer than $`\lambda(t-(p+1)d)`$ new points, with counts $`f_i`$. In the old ground set forbid

```math
 g_i=\min\!\left(n_i,\left\lceil\frac{n_i f_i}{m_i}\right\rceil+p\right)
```

points per class. In total these number less than $`t`$, since $`n_i/m_i\le1/\lambda`$. For a profile $`a`$ of an old edge avoiding them we have $`a_i\le n_i-g_i`$. If $`a_i\gt0`$ then the cap in $`g_i`$ is inactive. Hence $`a_i+p\le n_i-n_i f_i/m_i`$ and $`b_i\le m_i-f_i`$. The same conclusion holds for $`a_i=0`$. Thus some new edge avoids the given set.

**Local transversals.** Take any $`p`$ new edges with repetition allowed. Choose an old profile for each, writing $`a_{ji},b_{ji}`$ for the counts of edge $`j`$ in class $`i`$. We construct $`p`$ old edges so that the indices of the edges containing any old point form a subset of the indices at some new point. Any hitting pair of old points then supplies at most two new points hitting the new edges.

In new class $`i`$, associate to each point its vector of incidences in $`\{0,1\}^p`$. Their average has coordinates $`b_{ji}/m_i`$. By Carathéodory's theorem the average is a convex combination of at most $`p+1`$ incidence vectors occurring there. Multiply their weights by $`n_i`$, round down to integers and distribute the leftover units among these same vectors to get a total of $`n_i`$. Assign the resulting vectors to the old points of class $`i`$.

For a row with $`b_{ji}=m_i`$, every vector used has a one there. For $`0\lt b_{ji}\lt m_i`$, the fractional row count was at least $`a_{ji}+p`$ and rounding down lost strictly less than $`p+1`$. Its new integer count is at least $`a_{ji}`$. A zero row needs nothing. Erase surplus ones in each row to obtain exactly the old counts. This preserves the subset condition. The old edges belong to $`H`$ by invariance. This proves locality of $`H'`$.

## Comparison at arbitrary ranks

Let $`K\gt 2d`$ be an integer and put $`\lambda=(K-2d)/(k+pd)`$. We claim

```math
 F_d(K)\ \ge\ \frac{K-2d}{k+pd}\big(F_d(k)-(p+1)d\big)-2d .
```

Apply the construction to an extremal family at rank $`k`$. If the new ground set has at least $`K`$ points, include all $`K`$-element supersets of members of $`H'`$. The family is still invariant and local. A set of fewer than $`\min(\tau(H'),1+\sum_i m_i-K)`$ points misses one of these supersets. Indeed it misses some member of $`H'`$ and leaves at least $`K`$ points available for extension.

Since any $`\sum_i n_i-k+1`$ old points form a transversal, $`\sum_i n_i\ge k+t-1`$. Consequently

```math
 \sum_i m_i-K\ \ge\ \lambda(t-1-pd)-2d
 \ \ge\ \lambda(t-(p+1)d)-2d .
```

This gives the comparison in the case just considered. If there are fewer than $`K`$ points, the same display makes its rightmost term negative, and the comparison follows as well.

Set $`c_d=\limsup_{k\to\infty}F_d(k)/k`$. It lies in $`[1/(p-1),2]`$. For the lower endpoint take all $`k`$-sets on $`k+\lfloor(k-1)/(p-1)\rfloor`$ points. The union of any $`p`$ complements misses a point. The upper endpoint follows from the disjoint collection argument.

For fixed $`d,K`$, let $`k`$ tend to infinity in the comparison along a subsequence realizing $`c_d`$. This gives $`F_d(K)\ge(K-2d)c_d-2d\ge Kc_d-6d`$. The latter inequality is automatic for $`K\le2d`$. In particular the ratio converges for fixed $`d`$. Conversely hold $`d,k`$ fixed and let $`K`$ tend to infinity after dividing by $`K`$. Then

```math
 F_d(k)\le c_d(k+pd)+(p+1)d\le c_d k+(3p+1)d.
```

This proves the theorem, since allowing more classes cannot decrease the maximum.

## An obstruction to nonconvergence

The unrestricted maximum $`f(k,p,2)`$ has lower limiting ratio at least $`c_*`$. Finite families suffice here. Failure of a cover of bounded size has a finite witness by branching on the points of a missed edge at each step through the given bound.

Suppose local families at ranks $`k\to\infty`$ have transversal numbers at least $`(c_*+\varepsilon)k`$ for fixed $`\varepsilon\gt0`$. Delete the members meeting any specified set of $`e`$ vertices. If the remaining family is contained in a local family of $`k`$-sets invariant on $`d`$ classes, then

```math
 e+(3p+1)d\ge\varepsilon k .
```

Indeed adding the deleted vertices to a cover of the larger local family gives a cover of the original one. Thus nonconvergence in the general question would require examples resisting even this enlargement after deletion. We do not show that every family admits an enlargement with $`e+d=o(k)`$.
