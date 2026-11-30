# A marked two-palette model at the squared-slack threshold

Partial result for [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). Let δ=(Δ−n+2)/n→0 in diameter-one, centroid-zero normalization. The short length scale δ and the near-diameter deficit scale δ² can be coupled in one limiting model. This yields a shared positive measure budget and explicit obstructions to inferring stronger geometry from that budget alone.

## 1. Extract the marked normal charts and the two global palettes

Choose any sequence of completions L, and any moving normal origins α and α+π. In the first chart put s=(normal−α)/δ; in the second use s=(normal−α−π)/δ. For an input point use any outward normal at its radial projection and give it mark β equal to its radial depth in L divided by δ². The marks lie in [0,C] by the [squared slack estimate](completion-bootstrap.md). Count inputs with weight 1/(nδ) in either chart, including multiplicities in both coordinates. An interval of normal length δ subtends polar angle O(δ) by the 1-Lipschitz support map, and the radial projections have the actual inputs' angles. Hence by the [angular discrepancy bound](global-phase-from-local-gaps.md), masses in bounded coordinate windows are uniformly bounded; extract vague marked limits μ_+, μ_−. No claim is made that the normal measure is absolutely continuous. In particular corner ambiguity need not disappear at this scale; keep the selected outward normals throughout the extraction.

With the same origins extract compact-uniform limits A,B of
~~~
A_n(s)=∫_0^s ρ(α+δv)dv,    B_n(s)=s−A_n(s).
~~~
Both are nondecreasing 1-Lipschitz functions. The coarse curvature bound guarantees positive lower slopes for intervals larger than a fixed constant, not strict increase at arbitrarily small scales.

From the global exact palette (including self-label zero), form the two measures
~~~
Λ_n^short = (1/(nδ)) ∑_d δ_(d/δ),
Λ_n^long  = (1/(nδ)) ∑_d δ_((1−d)/δ²).
~~~
The short CDF estimate and the [cap upper bound](rounded-completion-diameter-tails.md#2-grid-of-supporting-caps-gives-the-global-upper-bound) bound these masses on compact windows. Pass to a common subsequence with vague limits Λ^short, Λ^long on [0,∞). They do not depend on the choice of moving normal origin: when comparing several charts along one extracted subsequence, these same palette limits apply.

## 2. The two row operators

Let a pin in the first chart approach a marked site (s,β). The limiting normalized short row is the pushforward of μ_+ by
~~~
(t,γ) ↦ |A(t)−A(s)|.
~~~
Indeed the boundary displacement in that local chart is δ(A_n(t)−A_n(s)) times the limiting tangent, plus O(δ²), using the support-point integral. The two radial depth errors are O(δ²), invisible after division by δ. For every fixed bounded short scaled distance, possible partners are within O(δ) in polar angle from the pin by its radius bounded below and the chord identity. Use the coarse curvature bound to convert this to O(δ) in chosen normal angle, allowing corners of size O(δ). Thus every compactly supported short-distance test is evaluated within a bounded chart window.

The limiting normalized long row is the pushforward of μ_− by
~~~
(t,γ) ↦ ∫_s^t (A(v)−A(s))dB(v) + β + γ.
~~~
The projected chord deficit divided by δ² has the same uniform expansion as in the [parabolic proof](parabolic-curvature-rigidity.md#2-the-parabolic-deficit-of-a-chord-is-a-bregman-divergence), without requiring A or B to be strictly increasing. The new terms are actual depth marks: the two radial directions differ from the corresponding outward normals by O(sqrt(δ)), so the longitudinal loss from moving both points inwards is δ²(β+γ)+o(δ²), uniformly. Near-diameter partners at bounded scaled deficit localize to the opposite chart by the cap bound and coarse curvature, since the cap radius is O(δ). For both pushforwards convergence follows by testing against continuous compactly supported functions: after localization the distance kernels converge uniformly, and the marked point measures have uniformly bounded local mass. In the second chart interchange A and B, and μ_+ and μ_−.

## 3. The omissions budget couples the rows

Write R^short and R^long for the two limiting row measures at any pin limit, including a pin which has zero weight in the limiting marked law. Then
~~~
D^short := Λ^short − R^short ≥ 0,
D^long  := Λ^long  − R^long  ≥ 0,
D^short([0,∞)) + D^long([0,∞)) ≤ 1.
~~~
Indeed every exact row uses its labels injectively and the global list omits exactly s_n=Δ−n+1 labels at that pin. For fixed compact test windows in the two scaled coordinates, the underlying length ranges are disjoint for large n. The nonnegative residual mass over both windows is therefore bounded by s_n/(nδ)<1, not two separate allowances of one. Pass to the limit against nonnegative compactly supported tests bounded by one, then exhaust the half-line. Nonnegative domination includes atoms and remains valid across all charts obtained along the subsequence.

Centering this construction at a diameter edge gives a pin of zero depth at normal coordinate zero in each chart; the exact diameter chord saturates the supports, so the chosen normals can be taken in the direction of that chord and its opposite. These pins may be exceptional with zero marked measure, because nδ→∞; nevertheless their row profiles satisfy the same budget.

## 4. Two barriers within these necessary conditions

The following are abstract limiting data, not planar isosceles-free constructions.

**Atomic angular packets are compatible.** Set A=B=id/2. Put equal masses m=T/(2π) at each normal site jT in both charts, all with depth zero. This satisfies normal interval discrepancy O(1) from mass per angle 1/(2π); both projected chart densities have the correct large-scale average. At every pin the short row consists of atoms at |j|T/2 with coefficient m per j, and the long row of atoms at (jT)²/8, again with coefficient m per j. Take these as the global palette measures. The budget is zero and the two special diameter pins are present. The limiting atom at a distance can represent many distinct exact labels; isosceles-freeness at finite scale does not by itself forbid atoms in a rescaled row measure. The large-window short and long counts have the same leading linear and square-root behavior as the circle.

**A nonzero inward depth is also compatible.** Again use A=B=id/2. In both charts put measure ds/(2π) at constant mark β=b>0. Include one exceptional pin at (0,0) in each chart, with zero limiting counting weight. All short rows equal Lebesgue measure times 2/π on positive distances. For long rows the regular pins have density
~~~
g_(2b)(x) = (sqrt(2)/π) 1_(x>2b)/sqrt(x−2b);
~~~
the exceptional pins have g_b. This follows by pushing dt/(2π) under (t−s)²/8 plus the sum of the two depth marks. Take the common long palette density to be max(g_b,g_(2b)). It equals g_b on (b,2b) and g_(2b) on (2b,∞). The excess over the regular row is ∫_b^(2b)g_b = (sqrt(8)/π)sqrt(b). The excess over the exceptional row is the same: integrate the difference of the two shifted inverse-square-root functions from 2b to M, then let M grow. Choosing b small gives total budget at most one for every pin, including the zero-depth exceptional pins. The limiting long rows still have the sharp leading square-root behavior as their cutoff grows. This shows why in this model the existence of a diameter pair and the combined row budgets do not imply that all radial depths vanish at scale δ².

**Remaining gap.** These are only necessary measure conditions. A finite near-floor configuration must realize almost every common exact label as a matching while retaining its distinct short labels. The limiting model ignores the internal structure of repeated neighborhoods at smaller scales. A contradiction must use additional exact geometry or multiscale constraints; neither example is a counterexample to #657.

The [checker](verify_critical_scale_marked_palettes.py) checks the atomic profiles and exact finite omission bookkeeping, and verifies the converging residual-mass formula by interval bounds.
