# Rare distances when the second-largest distance is frequent

**Partial result for [Erdős #132](https://www.erdosproblems.com/132), [issue #1407](https://github.com/1337isnot1337/solved-conjectures/issues/1407).** Call a positive distance rare if it occurs among at most $`n`$ unordered pairs of the $`n`$ distinct planar points. Suppose the second-largest distance occurs more than $`n`$ times. Then the number $`K`$ of rare distances satisfies

```math
K \ge 3n/4-O(n^{2/3}).
```

The leading coefficient is sharp along an infinite sequence of orders. This does not give a cutoff for [Pach's question for every order above four](https://ems.press/content/serial-article-files/53597#page=65), an exact minimum, or a classification of the minimizers.

## Lower bound

Write $`D`$ for the number of positive distances. At most $`\binom n2/(n+1)\lt n/2`$ distances can fail to be rare. Thus we can assume $`D\le 2n`$. By [Clemen, Dumitrescu and Liu, Theorem 1.3](https://arxiv.org/html/2505.04283v5#S2.SS2), the first two convex layers together have more than $`2n/3`$ vertices. One layer gives more than $`n/3`$ points in convex position. For sufficiently large $`n`$ this exceeds $`n^{1-1/4096}`$.

Apply the repository's [Fishburn inverse theorem and the overlap bound in Section 4](../fishburn-polygon-rigidity/proof.md) with $`C=2`$. Apart from a possible point at the common center, the points occupy $`r=O(1)`$ concentric circles of distinct positive radii. The lists of distances for distinct unordered pairs of circles, including pairs with equal indices, have total pairwise intersection size $`O(n^{2/3})`$. Moreover,

```math
D\ge (r+1)(n-1)/4-O(n^{2/3}).
```

Within a circle with $`a`$ points a fixed distance has multiplicity at most $`a`$, by the degree bound two. Between circles with populations $`a,b`$ it has multiplicity at most $`2\min(a,b)\le a+b`$, by the same bound on either side. Hence every nonrare length must occur on at least two lists or involve the center. There are at most $`r`$ lengths of the latter kind. This proves the bound when $`r\ge2`$.

For one circle the center must be present and the second-largest distance must equal the radius $`R`$, since only that length can gain any pairs from the center. Choose two circle points at distance $`R`$ (the center supplies only $`n-1`$ pairs). From either of them at most two circle points are farther than $`R`$, since only the diameter of the point set is larger. Thus all but at most four circle points are within $`R`$ of both chosen points. They lie on the closed minor arc of angle $`\pi/3`$ joining them, as is seen by intersecting the two angular neighborhoods of radius $`\pi/3`$. Distances from one endpoint along this arc are strictly increasing, so $`D\ge n-6`$ and at most one distance is nonrare.

## Sharpness

Use two concentric regular $`m`$-gons with an angular offset of $`t=\pi/m`$, as in the [interwoven polygon construction](../fishburn-polygon-rigidity/proof.md). Take even $`m\ge6`$, set $`c=\cos t`$, and use radii $`1`$ and $`u=\sqrt{5c^2-1}-c`$. Then $`0\lt u\lt c`$ and

```math
1+u^2+2uc=4c^2.
```

Thus the largest cross distance, with angular separation $`\pi-t`$, equals the second-largest outer chord $`2c`$. The inner diameter is smaller. The cross pairs contribute $`2m`$ occurrences of $`2c`$ and the outer polygon contributes another $`m`$, exceeding $`n=2m`$. Each polygon has $`m/2`$ chord lengths, and the cross separations are the $`m/2`$ odd multiples of $`t`$ from $`t`$ to $`\pi-t`$. Hence $`K\le D\le 3m/2=3n/4`$.

This argument uses the cited research proof as a dependency. The deduction and construction were checked by the originating team only. No independent review or Lean verification is claimed.
