# Near-floor palettes exclude balanced clustered polygons

Partial result for [Erdős problem 657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This addresses a class of microscopic angular clustering left open by the [annular packing estimate](annular-packing.md). It is neither a proof for every circle limit nor a resolution of #657.

**Theorem.** Suppose isosceles-free planar sets with n points split into K clusters, where K and m=n/K both tend to infinity. Assume their sizes are m(1+o(1)) uniformly. Let h be the maximum cluster diameter and assume h=o(1/K). Up to a similarity, let b_i be the vertices of a regular unit-radius K-gon in cyclic order. Suppose the centroid c_i of cluster i is within O(h) of b_i, with a uniform constant. Then the number Δ of positive distances cannot satisfy Δ/n→1.

All asymptotics below are along a putative sequence with Δ/n→1. Indices are modulo K. Write e_i=b_i for the unit radial vector and T_i for its counterclockwise quarter-turn.

## Most chord bands are almost saturated

For offsets k separated from 0 and K/2 by a fixed positive fraction of K, the ideal chord lengths are separated from those at all other unsigned offsets by at least a constant times 1/K. All actual lengths for offset ±k are within O(h) of the ideal length, including the errors of both centroids. Thus their bands are exclusive, as in the [single-point polygon argument](microscopic-polygon-rigidity.md). Write L_k for the size of the positive distance palette in this band. At each pin in cluster i there are exactly |A_{i+k}|+|A_{i-k}| incident edges in the band, and these lengths are distinct. Each pin misses only s=Δ−n+1=o(n) labels in all bands combined.

Fix one pin. All but o(K) exclusive bands have L_k minus that pin's band size equal to o(m), uniformly on the retained bands: choose a vanishing threshold slowly enough, using the bound s=o(Km) on the sum of these nonnegative excesses. The uniform size assumption then gives L_k=2m+o(m) on the retained bands. Call them good. All pins in all clusters thus use all but o(m) labels of a good band. After centering the squared lengths by their common ideal squared length and dividing by h, their absolute values are bounded uniformly. Consequently the pinned first and second moments in a good normalized band agree to o(1) across **all** pins. This uses cancellation on the common labels, with the difference in row sizes also o(m). Every fixed interval of bulk offsets has at most o(K) nongood offsets.

## First moments straighten the centroids, up to parity

Write c_i=b_i+h w_i and decompose w_i=a_i e_i+t_i T_i. Both arrays are bounded. Put α=2πk/K and set
~~~text
B_i(k) = (1−cos α)(2a_i+a_{i+k}+a_{i−k})
         + sin α (t_{i+k}−t_{i−k}).
~~~
Up to o(1), this is the normalized squared-distance mean of a good band averaged over pins of cluster i. Indeed linearizing the squared length between centroids contributes twice the dot product of the model difference and w_i−w_{i±k}, then average over the two equally weighted branches. The within-cluster centered offsets have mean zero; the difference of the branch weights from 1/2 is o(1). The two signs follow from the tangential dot product of the outgoing model chord with T_i and T_{i+k}, both equal to −sin α. The error is uniform for good bulk offsets. Thus B_i(k) differs by o(1) from its index average, which is 4(1−cos α) times the mean ā of the a_i.

Set u_i=a_i−ā. Average this centered relation over all k from 0 to K−1, extending good bands to negative shifts by symmetry. For any fixed bulk cutoff, the nongood shifts in its bulk have density o(1); the excluded neighborhoods of 0 and K/2 have density tending to zero as the cutoff tends to zero. The expressions are bounded for all shifts, so the averaged error is o(1) in sup norm. Using the vanishing mean of u and the elementary averages of sine and cosine gives
~~~text
u_i = avg_k cos(2πk/K) u_{i+k}
      − avg_k sin(2πk/K) t_{i+k} + o(1).
~~~
Both discrete convolutions on the right are first harmonics in i (substitute j=i+k and expand the sine and cosine of the difference). Hence there is a bounded vector v in the plane, possibly depending on n, with u_i=v·e_i+o(1) uniformly.

Insert this into the centered relation at good bulk k. The sum of the two shifted radial harmonics is 2 cos α times the central harmonic, so
~~~text
t_{i+k}−t_{i−k} = −2 sin α (v·e_i) + o(1).
~~~
Division by sin α is uniform at any fixed bulk cutoff. The right side without the error is exactly the corresponding difference of v·T_i. Set r_i=t_i−v·T_i. Thus r_{i+k}−r_{i−k}=o(1) uniformly on the good bulk. For any j average r_j−r_{j−2k} over k. The same bounded-error and vanishing-cutoff argument shows this average is o(1). The shifts by 2k sample the indices uniformly if K is odd, or uniformly within j's parity class if K is even. Thus r_i is uniformly within o(1) of a constant on each such class.

It follows that the centroids are within o(h) of a model with center h v, radius 1+h ā, and each parity class rotated from the ideal polygon by h times its own constant. For K odd there is only one phase. This follows by expanding that translated and rotated model to first order in h. For any even shift if K is even, or any shift if K is odd, its model chord baseline is therefore the same at every index. The corrected radial and tangential frames differ from the old ones by only O(h).

## Two good offsets synchronize the shapes of the clusters

Choose k in [K/10,K/6] with both k and 2k good, and take k even if K is even. Such k exist for large K since only o(K) bulk offsets are nongood and doubling is injective on this interval. Both angles are bounded away from 0 and π. In each of these good bands use the new common model squared chord baseline to normalize by h. The o(1) agreement of pinned moments persists, as the common baseline changes by only O(h).

For a point p in cluster i write P=(p−c_i)/h. The linearized pinned first moment in either band is the dot product of P with the sum of its two model outgoing differences, up to o(1). That sum equals 2(1−cos α)e_i for the k band in the original frame, with an o(1) correction. The two other clusters have centered mean zero. As this pinned moment is independent of p to o(1), averaging over p in its cluster shows that the radial component P·e_i is o(1) uniformly.

Let z be P·T_i, and let M_i be the mean of z² in cluster i. The tangential means in the actual centered clusters are exactly zero. Up to o(1) in the normalized squared lengths, the two branches seen from that pin are
~~~text
λ(z'−z) for points in i+k,
λ(z−z') for points in i−k,
where λ=2 sin α.
~~~
The centroids contribute a common baseline to this accuracy, by the straightening step. The normalized pinned second moment is therefore λ² times
~~~text
z² + (M_{i+k}+M_{i−k})/2
~~~
up to uniform o(1). It agrees across all pins and clusters. Averaging first in the cluster and then in the index gives
~~~text
M_i + (M_{i+k}+M_{i−k})/2 = 2 M̄ + o(1).
~~~
The same holds with 2k in place of k. For x_i=M_i−M̄ let U be the shift by k and put T=U+U inverse. The first identity gives T x=−2x+o(1); the second gives (T²−2I)x=−2x+o(1). Applying T again to the first gives (T²−2I)x=2x+o(1), since T has sup norm at most 2. Hence x=o(1) uniformly. The pinned second-moment identity now shows that z²=M̄+o(1) at every pin.

Some cluster attains diameter h. Its scaled radial width is o(1), so its scaled tangent width is 1+o(1). Thus a=sqrt(M̄) is bounded below by a positive constant. All scaled points have z within o(1) of either +a or −a and radial component o(1). Since the tangent means are zero, each sign part in every cluster has size m/2+o(m), uniformly. Each sign part has diameter o(h).

## Extreme subbands force an impossible second scale

In the k band the normalized squared lengths lie within o(1) of three values −2λa, 0, and 2λa, uniformly separated because a and λ are bounded below. At a pin in either sign part the high and low subbands each have a unique partner sign part, one in i+k and one in i−k. The middle subband has two. This follows directly from the two signed difference formulas. At any pin, these subbands account for m/2+o(m), m+o(m), and m/2+o(m) distinct labels. Since the whole k band has size 2m+o(m), each extreme subband's whole palette has only m/2+o(m) labels.

Let h' be the maximum diameter of any sign part. It is positive for large n since m tends to infinity, and h'=o(h). Pick a sign part B attaining diameter h' and one of its two unique extreme partners D. For any pin of B, its squared-distance row to D has |D| distinct labels and misses only o(m) labels in that extreme subband. All rows to this same D lie within O(h') of the squared distance between the centroids c_B,c_D. This last bound uses only that both parts have diameter at most h', not a comparison with baselines for other pairs. Cancel common labels after subtracting the shared local baseline. The means of the squared-distance rows from any p,p' in B differ by o(h'). By the distance mean identity this difference is
~~~text
|p−c_D|²−|p'−c_D|² = 2(p−p')·(c_B−c_D) + O(h'²).
~~~
Apply this at both partners. Their directions are uniformly nonparallel: in the model frame they have radial component 1−cos α and tangential components of opposite sign ±sin α, with α bounded away from 0 and π. Thus |p−p'|=o(h') uniformly, contradicting the chosen diameter. This proves the theorem.

**Remaining gap.** The general circle limit does not supply near-equal angular clusters, separated chord bands, or centroid control at the scale of the cluster diameter. This result rules out a regular clustered model with unboundedly many growing clusters, including first-order centroid errors. It does not yield a corresponding obstruction for arbitrary fixed Δ/n=C greater than 1, because the global palette budget is then insufficient to saturate typical bands.

The [supporting check](verify_clustered_polygon_rigidity.py) tests the first-order dot-product identity, the parity harmonic step, the two-shift synchronization identity, and the extreme partner switch. It is not used to prove the asymptotic theorem.
