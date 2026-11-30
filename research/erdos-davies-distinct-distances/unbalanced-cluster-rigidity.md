# Regular angular clusters need neither mass balance nor accurate centroids

Partial result for [Erdős problem 657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This strengthens the [balanced regular-cluster result](clustered-polygon-rigidity.md); it is not a resolution of #657.

**Theorem.** Suppose a sequence of isosceles-free planar sets A of n points, after a similarity, splits into K nonempty clusters A_i, with K→infinity and m=n/K→infinity. Let e_i be the corresponding vertices of a unit-radius regular K-gon. Assume only
~~~text
max over i and p in A_i of |p−e_i| = o(1/K).
~~~
Then Δ(A)/n cannot tend to 1. In particular no assumptions of uniform cluster sizes or of centroid errors at the scale of the cluster diameters are needed.

Throughout suppose to the contrary that Δ/n→1, and put s=Δ−n+1=o(n). All estimates concern this putative sequence. An offset is bulk if k/K stays in a fixed compact subinterval of (0,1/2); estimates on any fixed bulk cutoff can be combined by sending that cutoff to zero. Indices are modulo K.

## 1. The palette budget forces balance except at o(K) indices

The exclusive chord bands from the earlier proof require only the hypothesis in this theorem. For a bulk unsigned offset k let L_k denote the size of that band and let m_i=|A_i|. A pin in A_i realizes exactly m_{i+k}+m_{i−k} distinct labels in the band. Averaging over one pin per cluster, which is possible by nonemptiness, gives L_k≥2m. The same averaging, using that each pin misses only s labels across the entire palette, gives
~~~text
sum over bulk offsets k of (L_k−2m) ≤ s.
~~~
A good offset has L_k=2m+o(m), uniformly after choosing the threshold to tend to zero sufficiently slowly. There are only o(K) nongood offsets per fixed bulk cutoff. Extend the good shifts to their negatives.

One good offset gives m_i≤(2+o(1))m for all i. For each good k, the row bound at i+k gives m_i+m_{i+2k}≤2m+o(m). Average this over all k, allowing the bounded O(m) error on discarded shifts. First take the sequence limit at fixed bulk cutoff and then shrink the cutoff. If K is odd, the average of m_{i+2k} is m. If K is even, it is the average m_P within i's parity class P. In either case
~~~text
m_i + m_P ≤ 2m+o(m)
~~~
uniformly, where in the odd case the whole cycle is one class. In the even case averaging within P yields m_P≤m+o(m). Since the two classes have equal size and their means average to m, both means equal m+o(m). Therefore m_i≤m+o(m) uniformly, including in the odd case. Summing deviations from m shows that all but o(K) indices have m_i=m+o(m), uniformly on a set I of density one. The exceptional clusters need not be individually balanced.

Call a pin in A_i admissible for k if i and both i±k lie in I. For each good bulk k the admissible indices have density one. Every admissible row uses 2m+o(m) distinct labels, omitting only o(m) of the entire k-band palette. In any normalized coordinate in which the admissible rows remain bounded, their first and second moments agree to o(1). This comparison only cancels labels between pairs of admissible rows; it does not require bounding the values of extra labels that occur in no admissible row.

## 2. Optimizing a reference model removes large centroid errors

Write c_i for the actual centroid. Let h>0 be the maximum diameter over i in I. We will only apply local geometric estimates at indices in I; in particular all three clusters of an admissible row have diameter at most h.

A reference model, in complex notation with unit roots e_i, has vertices
~~~text
b_i = u + ζ_P e_i,
~~~
where u is a common center, the nonzero complex multipliers ζ_P have common modulus, and P runs over the parity classes if K is even or a single class if K is odd. Choose a model with least maximum centroid error D on I. Such a minimum exists for large n: the original model has error o(1/K); within this small error sublevel, using two indices in each class with their e_i a fixed distance apart bounds ζ_P−1 and u by o(1/K). This bounds the parameters in a compact set with moduli bounded away from zero. The same argument shows that the minimizing model differs from the original by o(1/K) at every index. Write H=max(D,h); it is o(1/K). If K is even let δ denote the (small signed) difference of the phases of the two ζ_P.

**Phase-splitting observation.** In the even case |δ|=O(H). Otherwise pass to a subsequence with |δ|/H→infinity. Choose a good odd k in any fixed bulk interval, such that the index i of a cluster of diameter h and i±k are all in I. Such k exist: a positive fraction of the interval is odd and each of the three constraints discards at most o(K) shifts (the choice of i already belongs to I). The model chord baselines for its two partner clusters have angles 2πk/K+δ and 2πk/K−δ, in some order, so their squared lengths differ by Ω(|δ|). The actual squared distances from any pin of this A_i to its two partners are within O(H) of these baselines. The two subbands are disjoint. Each such row realizes m+o(m) labels in each, so each subband contains at most m+o(m) labels by the aggregate upper bound L_k=2m+o(m). This remains true even if exceptional clusters supply additional labels. For a fixed partner, the row values across all pins in A_i have width O(h) about the actual centroid baseline, because both clusters have diameter at most h. Cancel common labels between rows after subtracting that baseline. The difference of their means is o(h), so the squared-distance centroid identity gives
~~~text
2(p−p')·(c_i−c_{i±k}) = o(h)
~~~
for all p,p' in A_i, separately in each direction. The omitted quadratic error is O(h²). The two directions are nonparallel with a uniform angle bound at the fixed bulk cutoff. Thus the diameter of A_i is o(h), impossible.

For even K collapse the two phases into one, changing each reference vertex by O(H); for odd K nothing is needed. Rescale, translate and rotate this common reference to the standard unit polygon. Its centroids on I are now within O(H) of the vertices. Changing coordinates preserves all equalities and the chord bands, since the similarity is common. We use H as a scale even if most actual diameters are much smaller; after similarity they are still O(H).

The [first-moment straightening](clustered-polygon-rigidity.md#first-moments-straighten-the-centroids-up-to-parity) gives centroid error o(H) in a new two-phase reference model. Here are the modifications for defective indices. On I, let a_i,t_i be the radial and tangential components of (c_i−e_i)/H after the common similarity. Fill both arrays by zero elsewhere. They are bounded. For a good bulk k, use only the admissible rows. Their centering and division by H keep all their values bounded, and their means agree to o(1). When averaged over pins in cluster i the mean equals, up to o(1),
~~~text
B_i(k) = (1−cos α)(2a_i+a_{i+k}+a_{i−k})
         + sin α(t_{i+k}−t_{i−k}), with α=2πk/K.
~~~
The bounded arrays and density-one admissibility give B_i(k)=avg_j B_j(k)+o(1) at each admissible index, as averaging over all indices instead of admissible ones costs o(1). For any i in I, only o(K) additional shifts have a defective partner. Averaging the centered equation over shifts still gives uniformly on I
~~~text
a_i−ā = avg_k cos α(a_{i+k}−ā) − avg_k sin α t_{i+k} + o(1).
~~~
This is a first harmonic. Write it as v·e_i, up to o(1), with v bounded. Insert it back on admissible triples to get t_{i+k}−t_{i−k}=−2 sin α(v·e_i)+o(1) at fixed bulk cutoff. For j in I apply this at i=j−k and average over k. At most o(K) choices have j−k or j−2k outside I, since any residue has at most two preimages under doubling. Subtracting the tangential component of v, the average again identifies a constant on j's parity class, or on the whole cycle for odd K. This reconstructs a common center, common radius, and up to two phases, with uniform o(H) error on I, by taking the corresponding first-order translation, scaling and rotations.

Undo the common similarity. The reconstructed model is eligible for the minimization, so D=o(H). As H=max(D,h) and h>0, eventually H=h, and D=o(h). The phase-splitting bound now gives |δ|=O(h) if K is even. For the rest of the proof keep the minimizing two-phase model. Its center, radius and frames differ from the original by o(1/K), and on I its errors are o(h). For every even shift if K is even, and every shift if K is odd, its chord baseline at that shift is common to all indices.

## 3. Synchronize shapes despite missing indices

Use good shifts k whose model baselines are common, at fixed bulk cutoffs. For each i in I there is such a shift with i±k in I. For admissible pins of that shift, center the squared distances at the common model baseline and divide by h. The earlier first-moment calculation gives uniform radial coordinate o(1) inside cluster i in the scaled centered coordinates (p−c_i)/h. Indeed the within-cluster centroid cancels the pinned mean, and the sum of the two outgoing model vectors has radial coefficient uniformly bounded away from zero. This yields the bound at every i in I, choosing the shift separately for each i.

Define M_i to be the mean squared tangent coordinate of this scaled cluster on I, and set it to zero elsewhere. Take the tangent frame of the model at each index. Tangent means on I are zero by exact centering. For any good shift with common baseline, and whose angle α is bounded away from 0 and π, the [previous second-moment calculation](clustered-polygon-rigidity.md#two-good-offsets-synchronize-the-shapes-of-the-clusters) yields
~~~text
z² + (M_{i+k}+M_{i−k})/2 = C_k + o(1)
~~~
for every admissible pin with tangent coordinate z, where C_k is common to all admissible pins. Here the normalized slopes tend uniformly to ±2 sin α (the model radius tends to one), so the equation follows by dividing by their square. The error is uniform for those shifts. Average over pins inside each admissible cluster and then over the indices, allowing o(1) loss from bounded placeholders at nonadmissible indices. This gives C_k=2 M̄+o(1).

For each i in I choose k in [K/10,K/6] with k and 2k good, k even if K is even, and all of i±k and i±2k in I. Only o(K) shifts fail any condition other than the fixed parity restriction. Apply the equation for k at i and at i±k, and for 2k at i. For x_j=M_j−M̄ these four equations imply x_i=o(1): the two equations at i±k give x_{i+2k}+x_{i−2k}+2x_i=−2(x_{i+k}+x_{i−k})+o(1), and the equations at i make the left side o(1) and the right side 4x_i+o(1). Thus M_i=M̄+o(1) uniformly on I. The pinned identity then gives z²=M̄+o(1) at every pin in those clusters.

The largest cluster in I has tangent diameter h(1+o(1)), so a=sqrt(M̄) is bounded below. The scaled points in every cluster of I therefore split into two tangent sign parts, near −a and +a, each of size m/2+o(m) by the centered mean, and each of diameter o(h).

Choose the largest sign-part diameter h' over I, positive since m→infinity. For its index i choose a good bulk shift with common baseline and both partners in I. The normalized squared distances for admissible pins concentrate near three separated values: a middle band and two extremes, as in the [balanced proof](clustered-polygon-rigidity.md#extreme-subbands-force-an-impossible-second-scale). At each such pin the extremes give one partner sign part in each of the two opposite cyclic directions. A single admissible row uses m/2+o(m) labels in each extreme and m+o(m) in the middle. With total band size 2m+o(m), each extreme contains at most m/2+o(m) global labels, regardless of extra distances from nonadmissible rows. Comparing squared-distance means into each fixed partner at the scale h' gives the same two nonparallel projection bounds as before, now o(h'). This contradicts the choice of h'. The theorem follows.

**Scope.** A macroscopic uniform-circle limit does not imply the existence of a regular macrogrid of nonempty clusters with radii o(1/K), or disjoint chord bands. If a length mixes unboundedly many neighboring chord bands, the budget used in Section 1 is unavailable. No claim is made for general Δ≤Cn with C>1. The [supporting check](verify_unbalanced_cluster_rigidity.py) checks the exact mass and shift identities, not the asymptotic theorem.
