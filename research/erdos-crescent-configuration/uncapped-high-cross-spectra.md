# High cross ranks force atomic cloud profiles without medium degree caps

**Erdős #217, issue #1188. Partial obstruction.** In the balanced four-cloud matching model, the degree caps on medium lengths are not needed to exclude all diffuse short-scale profiles. When medium and long axes have different limiting directions, every tight common short-scale profile is supported on finitely many points. The argument controls the limiting spectrum of high ranks even when most edges in a particular band have low ranks.

## Setup

Use the partition and matching-band hypotheses of [diagonal-band saturation](diagonal-band-saturation.md), but do not impose any medium degree caps. Thus the four clouds have size $`m+o(m)`$ with $`n=4m`$, and apart from deleted $`o(n^2)`$ edges, short lengths lie inside clouds and the other three bands each lie on a separate perfect matching of the four clouds. Each original rank is $`j\in\{1,\ldots,n-1\}`$, with $`j>n/2`$ called high. The saturation identity in that note uses only the matching condition: the total count of degree-zero or degree-three vertex incidences over high ranks is $`o(m^2)`$.

For one pair $`A,B`$ in a cross matching, let $`H_{AB}`$ be the retained high edges between the pair, and normalize edge counts by $`|A||B|`$. Pass to a subsequence along which their normalized total mass tends to $`h_{AB}\in[0,1]`$. Positions about the respective centers are divided by a common short length $`r`$; assume the empirical laws converge weakly at this scale and each cross center distance $`D`$ satisfies $`r/D\to0`$. No uniform boundedness of the original normalized positions is required.

For a high rank belonging to the matching, the degree from each vertex of $`A`$ into $`B`$ lies between one and two with the stated exceptions. For arbitrary subsets of start vertices and of high lengths, sum those degree bounds. The resulting normalized count for start fraction $`p`$ lies between $`p/2`$ and $`2p`$ times the corresponding count for the whole cloud, up to uniform $`o(1)`$. This holds at both endpoints. Also, the high mass in the opposite pair of this matching is within a factor two of that in $`AB`$, up to $`o(1)`$, by comparing the degree bounds over the same set of ranks. In particular positivity of the high mass is a property of the matching, not of just one of its two pairs.

## High-edge support lemma

Suppose $`h=h_{AB}>0`$ and the axis tends to a unit vector $`e`$ along the subsequence. Write $`\sigma,\tau`$ for the one-dimensional laws of the projection of the two normalized positions onto $`e`$. There is a limiting subprobability $`\gamma`$ on the $`(u,v)`$-plane, of mass $`h`$, for the two projected coordinates of a retained high edge in $`AB`$. It satisfies $`\gamma\le\sigma\otimes\tau`$, since the finite retained edges are subsets of the respective product. Tightness and subsequence extraction justify this description, and the local Taylor remainder from [long-rank visibility](long-spectrum-collapse.md) tends to zero in probability on every tight product. Thus the centered and normalized edge length converges to $`t=v-u`$ also on this subprobability. Write $`\beta`$ for its pushforward under $`t=v-u`$, with mass $`h`$.

The endpoint degree comparisons give, for the joint law of $`(u,t)`$ under $`\gamma`$, a lower bound $`(\sigma\otimes\beta)/2`$; for $`(v,t)`$ the lower bound is $`(\tau\otimes\beta)/2`$. These are inequalities of finite measures. To pass to the limit, test on rectangles with marginal-null boundaries, using the same uniform-error argument as in [short-spectrum visibility](short-spectrum-visibility.md).

First both projection supports are bounded. Choose $`M`$ with $`c=\beta([-M,M])>0`$. For $`\sigma`$-almost every $`u`$, the first lower bound and product domination give $`\tau([u-M,u+M])\ge c/2`$, by applying the two bounds to arbitrary sets of $`u`$. By tightness of $`\tau`$ this is impossible for sufficiently large $`|u|`$. Reverse the argument for $`v`$.

Now put $`a_-=\min\mathop{\mathrm{supp}}\sigma`$, $`a_+=\max\mathop{\mathrm{supp}}\sigma`$, and define $`b_-,b_+`$ analogously. Every endpoint support point must see every $`t`$ in the support of $`\beta`$. More precisely, the joint support contains the corresponding product and is contained in the set of feasible differences of points in the two compact supports. Applying this at the four endpoint extremes gives
```math
\mathop{\mathrm{supp}}\beta\subset
[\max(b_--a_-,b_+-a_+),\ \min(b_--a_-,b_+-a_+)].
```
The interval must be nonempty. Therefore the two projections have equal span, every high edge has the *same limiting centered longitudinal difference* $`t_0=b_--a_-=b_+-a_+`$, and $`\beta=h\delta_{t_0}`$.

Finally the first comparison, applied at that singleton, and $`\gamma\le\sigma\otimes\tau`$ show that $`\tau(\{u+t_0\})\ge h/2`$ for $`\sigma`$-almost every $`u`$. The reversed comparison gives $`\sigma(\{v-t_0\})\ge h/2`$ for $`\tau`$-almost every $`v`$. It follows that the two projection supports are finite, are exact translates, and each contains at most $`\lfloor 2/h\rfloor`$ points. If $`h=1`$ the full product is concentrated on the single difference, so both projections are singletons.

There is a stronger threshold for a one-point projection. If $`k`$ is the number of aligned atoms, their two weight vectors $`p,q`$ both have entries at least $`a=h/2`$. Write $`p_i=a+P_i,\ q_i=a+Q_i`$; then $`\sum P_iQ_i\le (1-ka)^2`$. Product domination on the aligned pairs gives
```math
h\le\sum_i p_iq_i\le (1-(k-1)a)^2+(k-1)a^2.
```
For $`k\ge2`$, the right side is at most $`(1-a)^2+a^2`$: its successive difference from $`k`$ to $`k+1`$ is $`2a(ka-1)\le0`$ whenever both are feasible. Solving $`h\le1-h+h^2/2`$ on $`0<h\le1`$ gives $`h\le 2-\sqrt 2`$. Thus any pair whose high fraction exceeds $`2-\sqrt 2`$ is flat along its axis at the common short scale, even if the pair still has positive low mass. Among the six cross pairs at least one has high fraction at least $`2/3`$, since their total high mass in the $`m^2`$ normalization is at least four. Consequently some cross pair is always flat.

## Applying the lemma to the four clouds

The three cross matchings have $`6m^2+o(m^2)`$ edges in total. All low ranks combined have only $`2m^2+O(m)`$ edges. Thus at least two cross matchings have high mass bounded below along a further subsequence. At least one is long. If the medium matching has positive high mass, apply the lemma to it and to such a long matching. If those two limiting axes are nonparallel at each cloud, both coordinate projections of each limiting cloud lie in finite sets. Their joint inverse image is a finite grid, with at most $`\lfloor 2/h_1\rfloor\lfloor 2/h_2\rfloor`$ points at a cloud whose two incident pairs have respective high fractions $`h_1,h_2>0`$.

If the medium matching has zero high mass, its $`2m^2+o(m^2)`$ edges fill the low budget automatically. The previous short and long product comparisons therefore hold for the full short and long edge sets without assuming any degree caps. The high-edge support lemma with $`h=1`$ flattens each cloud onto a line. The short joint-law comparison makes every cloud support compact even when it was not assumed to be compact: choose a bounded distance interval $`[0,M]`$ of positive pair-law mass and apply the lower comparison, which would force a fixed positive mass within $`M`$ of arbitrarily distant support points if the support were unbounded. Then the diameter argument of the short-spectrum note puts every support point in extreme position, so each cloud has at most two support points. With separated long axes and $`r=o(D\sin\theta)`$, the quantitative argument in the long-spectrum note still applies and rules out all nontrivial tight profiles in this case.

This eliminates the atomless profile in the uncapped model, but does not eliminate a finite atomic grid when the medium matching has positive high mass. In particular the lemma does not let one conclude that the *full* cross-distance spectrum collapses in a band with positive low mass. The unrestricted [Erdős #217](https://www.erdosproblems.com/217) remains open.
