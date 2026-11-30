# Quantitative trimming for two saturated clusters

Partial result for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This makes the outlier alternative in [two-cluster rigidity](two-cluster-parabolic-rigidity.md) quantitative.

Let P,Q be distinct clusters in a diameter-one isosceles-free set, with centroids separated by at least a fixed d>0. Write t_P,t_Q for their positive diameters and L for the palette of squared cross distances. Set
~~~text
η = (|L| − min(|P|,|Q|))/|L|,
H = t_P+t_Q,
E = η+H².
~~~
Use centroid coordinates and the common transverse unit vector f perpendicular to the centroid baseline, as before. For all small enough E (depending only on d), one of the following holds, with implicit constants depending only on d.

1. Both transverse profiles, after individual diameter normalization, lie within O(E) of the two points −1/2 and +1/2. Each sign packet has proportion 1/2+O(E) in its own cluster.
2. The two normalized transverse second moments are both O(E). For any small fraction ρ>0, one can discard at most ρ of each cluster, keeping cores of respective diameters O(sqrt(E/ρ) t_P) and O(sqrt(E/ρ) t_Q). The resulting cross-palette defect is at most η+ρ.

Thus even when the original diameter is set by outliers, a near-saturated cross palette allows simultaneous trimming at an explicit cost. In particular taking ρ=sqrt(E) either yields balanced sign packets or reduces both diameters by a factor O(E^(1/4)) while increasing the defect by at most sqrt(E).

## 1. A uniform error bound for the transverse product

Let D be the range of L. Comparing every row and column average to the uniform average of L costs at most ηD. Each row or column differs from the full uniform law by total variation at most η. With M the global squared cross-distance mean, the centered identity from the preceding checkpoint has two marginal error terms of size at most 2ηD each. Therefore
~~~text
D ≤ 8ηD + 8t_P t_Q,
sup |a·e|/t_P = O(t_P + η t_Q),
sup |b·e|/t_Q = O(t_Q + η t_P).
~~~
Here the second pair follows from solving the marginal identities for the dot product with the centroid baseline; its length is at least d. For sufficiently small E the range bound absorbs the first term. In the normalized product −2(a/t_P)·(b/t_Q), the longitudinal part is O(H²). Thus the centered squared cross matrix divided by t_P t_Q differs uniformly from −2XY by O(E), where X=(a·f)/t_P and Y=(b·f)/t_Q.

Both variables are in [−1,1] and have mean zero. Moreover their oscillations are each between 1−O(H²) and one: choose diameter endpoints, use their normalized longitudinal difference O(H), and apply the Pythagorean identity. Squaring the bounded cross model costs O(E) in each row's second moment. The total variation comparison and boundedness give the same error when comparing any two rows' moments. Consequently
~~~text
osc(X²) mean(Y²) = O(E),
osc(Y²) mean(X²) = O(E).
~~~

## 2. Either balance or trim

Let V_X=mean(X²) and V_Y=mean(Y²). If V_X≤1/16, then some X² is at most 1/16, and another is at least 1/5 for small enough E because osc(X)≥1−O(H²). Hence osc(X²) is bounded below, and the first inequality gives V_Y=O(E). For small enough E this is also at most 1/16, so the other inequality gives V_X=O(E). The argument is symmetric if V_Y≤1/16. If both exceed 1/16, both squared oscillations are O(E). Their maxima are bounded below, so the oscillations of the magnitudes |X|,|Y| are also O(E). Each variable takes both signs, by zero mean and the positive lower magnitude. Its total oscillation is therefore twice the common magnitude up to O(E), which forces the magnitude to be 1/2+O(E). Zero mean gives the claimed proportions.

In the small-variance alternative, at most a fraction ρ of X or Y observations have magnitude exceeding a sufficiently large constant times sqrt(E/ρ), by Markov's inequality. The longitudinal coordinate already has width O(H)=O(sqrt(E)) in each normalized cluster, so the retained diameters are O(sqrt(E/ρ)) times their original values. If L' is the new cross palette and m' is the smaller retained cluster size, then
~~~text
(|L'|−m')/|L'| ≤ 1−m'/|L| ≤ η+ρ.
~~~
The centroids of the cores remain within the original clusters' diameter bounds of the original centroids, so they stay macroscopically separated.

**Remaining gap.** Repeated trimming has a cost. In the collapse alternative the core at the next step has error at most O(sqrt(E)), larger than the original error for small E. This allows any fixed number of simultaneous scale reductions as E→0, unless a balanced split occurs first, but gives no contradiction with arbitrarily long hierarchies supported by smaller and smaller exceptional populations. In the balanced case the result still forces a transverse packet split, not a proof that the packets cannot realize the required exact labels.

The [checker](verify_transverse_trimming.py) tests the two moment identities of the product model and both branches of the finite scalar dichotomy.
