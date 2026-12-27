# The number of topological curve types

OpenAI Codex and Cinna Davis

Let $`S`$ be a connected orientable surface of finite type with $`q=-\chi(S)>0`$. Curves here are free homotopy classes of closed curves, up to reversal, that are primitive, essential and nonperipheral. We use the intersection form $`\iota`$ of [Aougab and Souto](https://arxiv.org/pdf/1606.06067v1#page=3), so $`\iota(\gamma,\gamma)=2J(\gamma)`$ where $`J`$ counts unordered self-crossing pairs. Let $`O(K,S)`$ be the number of mapping class group orbits of curves with $`\iota(\gamma,\gamma)\le K`$. Logarithms are natural.

**Theorem.**

```math
\lim_{K\to\infty}\frac{\log O(K,S)}{\sqrt K}=\pi\sqrt{|\chi(S)|}.
\tag{1}
```

For closed $`S`$ this is [Conjecture 1 of Aougab and Souto](https://arxiv.org/pdf/1606.06067v1#page=15). They proved the lower bound for closed surfaces and an upper bound with constant $`4\sqrt{2|\chi(S)|}`$. If one counts each self-crossing once and asks for at most $`K`$ of them, the constant is $`\pi\sqrt{2|\chi(S)|}`$.

It does not matter which mapping class group is used. The orientation-preserving group and the group fixing every puncture have finite index in the group of all homeomorphisms up to isotopy, so the counts differ by a bounded factor. We may also discard simple curves, which have finitely many types. So assume $`J(\gamma)\ge1`$, and put $`T=\sqrt K`$.

The upper bound has two inputs from the note on [curves with bounded length and self-intersection](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/README.md). The first is its [counting lemma](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/PIECES.md), which permits a limited number of long windings along fixed geodesics to be cut out. The second is the projection lemma in [§1 of its winding note](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/WINDING.md). The new step is to find, in each orbit, a representative with few long windings on one of finitely many fixed surfaces.

## 1. A metric and a pants decomposition

By [Aougab and Souto, Theorem 1.2](https://arxiv.org/pdf/1606.06067v1#page=2) there is a complete hyperbolic metric $`\rho`$ of finite area on $`S`$, depending on $`\gamma`$, with

```math
\ell_\rho(\gamma)\le4\sqrt{2q\,\iota(\gamma,\gamma)}=O_S(T).
\tag{2}
```

An [earlier theorem of Aougab, Gaster, Patel and Sapir](https://arxiv.org/abs/1603.06303) also gives $`O_S(T)`$. Only this order is needed. From now on $`\gamma`$ is the $`\rho`$-geodesic. It has exactly $`J(\gamma)\le K/2`$ unordered crossing pairs.

By Bers' theorem there is a pants decomposition of $`(S,\rho)`$ whose cuffs have length at most $`B=B(S)`$. We may take $`B\ge1`$. Call a cuff **short** if its length is at most $`1/2`$, and treat cusps as short cuffs of length zero.

The standard collar of a cuff of length $`\ell`$ has half-width $`\mathop{\mathrm{arcsinh}}(1/\sinh(\ell/2))`$. Its boundary curves have length $`\ell\coth(\ell/2)\ge2`$. The standard cusp neighborhood is bounded by a horocycle of length 2. The open neighborhoods are embedded and pairwise disjoint. For a short cuff $`c`$ let $`A_c`$ be the smaller annulus bounded by the two equidistant curves of length 1. For a cusp let $`A_c`$ be the neighborhood bounded by the horocycle of length 1. The boundary of $`A_c`$ is at distance at least $`\log2`$ from the boundary of the standard neighborhood, because $`\cosh(r+s)\le e^s\cosh r`$.

An **excursion** is the restriction of $`\gamma`$ to a component of positive length of the parameter set $`\gamma^{-1}(A_c)`$ for a short cuff $`c`$. Isolated tangencies are ignored. Lifts of $`A_c`$ and of the standard neighborhood are convex, so a lift of $`\gamma`$ meets each of them in one interval. An excursion is thus a geodesic arc, and $`\gamma`$ leaves the standard neighborhood before its next excursion. It never stays inside, since it is not a cuff. Hence there are at most $`\ell_\rho(\gamma)/\log2=O(T)`$ excursions. The other cuffs have length between $`1/2`$ and $`B`$. Their collars have width bounded below, so $`\gamma`$ crosses them $`O(T)`$ times in total.

## 2. Windings and crossings

Measure positions along a short cuff $`c`$ of positive length $`\ell`$ by the foot of the perpendicular, divided by $`\ell`$. Then the deck translation along a lift of $`c`$ is $`x\mapsto x+1`$. At a cusp use the horizontal coordinate with the same normalization. An excursion either **returns** to the boundary curve of $`A_c`$ through which it entered or **crosses** $`A_c`$.

**Returning excursions.** Let $`w\ge0`$ be the absolute difference of the coordinates of the two endpoints. The lifted arc stays on one side of the lift of $`c`$, in a strip whose boundary line contains both endpoints. Two such arcs with strictly interleaved endpoints on that line cross, and they cross once because they are geodesics.

* The translates of one arc by the integers $`0\lt n\lt w`$ cross it. So it has at least $`w-1`$ self-crossings.
* For two different excursions on the same side of $`c`$ with windings $`w`$ and $`w'`$, the integer shifts that interleave the endpoints form two open intervals of length $`\min(w,w')`$. So they have at least $`2\min(w,w')-2`$ mutual crossings.

**Crossing excursions.** Orient each such arc from the left side of $`c`$ to the right side. Let $`w\in\mathbb R`$ be the coordinate of the right endpoint minus the coordinate of the left endpoint. Consider two different excursions with left coordinates $`x,x'`$ and windings $`w,w'`$. If we shift the second lift by $`n`$, the order of the endpoints on the left line and on the right line is opposite exactly when $`n`$ lies strictly between $`x-x'`$ and $`x-x'+w-w'`$. In that case the arcs cross. So two excursions have at least

```math
|w-w'|-1
\tag{3}
```

mutual crossings.

Different shifts give different parameter pairs, up to the exchange $`n\mapsto-n`$ for a single arc. Different excursions use disjoint parameter intervals. Therefore the sum of all these lower bounds, whenever positive, is at most $`J(\gamma)\le K`$.

**Normalizing the twist.** Let $`w_1,\ldots,w_n`$ be the windings of the excursions crossing $`c`$, let $`\mu`$ be one of them that is a median, and let $`N_c`$ be an integer with $`|\mu-N_c|\le1/2`$. Put $`w_j'=w_j-N_c`$. If no excursion crosses $`c`$ take $`N_c=0`$. The number $`N_c`$ will be removed by a Dehn twist.

**Lemma 1.** Let $`4\le R\le K`$. Over all short cuffs and cusps, at most $`O_S(\sqrt{K/R})`$ excursions have $`w>R`$ (returning) or $`|w'|>R`$ (crossing). Every returning excursion has $`w\le K+1`$ and every crossing excursion has $`|w'|\le K+2`$.

**Proof.** There are at most $`3q`$ cuffs and cusps, so consider one side of one of them. If $`m`$ returning excursions have $`w>R`$, then $`(2R-2)\binom m2\le K`$, and $`m=O(1+\sqrt{K/R})=O(\sqrt{K/R})`$. The bound $`w\le K+1`$ follows from the self-crossings.

For crossing excursions let $`m_+`$ be the number with $`w_j'>R`$. Then $`w_j-\mu>R-1/2`$. At least $`n/2`$ of the excursions have winding at most $`\mu`$. These are different from the $`m_+`$ chosen ones, and by (3) each pair formed from the two groups crosses at least $`R-3/2`$ times. Thus

```math
m_+\cdot\frac n2\cdot\left(R-\frac32\right)\le K,
\qquad m_+\le n,
```

so $`m_+^2\le 2K/(R-3/2)`$. The same holds for $`w_j'\lt-R`$. Comparing with the excursion of winding $`\mu`$ gives $`|w_j-\mu|\le K+1`$ and the last bound. ∎

## 3. Passing to finitely many fixed surfaces

Up to homeomorphism $`S`$ has finitely many pants decompositions. For each one, $`P`$, let $`X_P`$ be the hyperbolic surface made from pairs of pants with all three boundary lengths equal to 1, glued in the pattern of $`P`$ so that the feet of the seams match in some fixed way. The seams of a pair of pants are the three shortest arcs between different boundary curves. If $`S`$ is closed then $`X_P`$ is closed. Otherwise the punctures of $`S`$ correspond to the geodesic boundary curves of $`X_P`$. In both cases $`-\chi(X_P)=q`$.

**Lemma 2.** There are a pants decomposition type $`P`$, a homeomorphism $`f`$ from $`S`$ to $`X_P`$ (to its interior if $`S`$ has punctures) and a closed path $`\gamma^*`$ in $`X_P`$ freely homotopic in $`X_P`$ to $`f(\gamma)`$, such that $`\gamma^*`$ consists of

* paths of total length $`O_S(T)`$, and
* one segment along a cuff of $`X_P`$ for each excursion, of length at most $`w+1`$ or $`|w'|+1`$, respectively.

**Proof.** Take the pants decomposition from §1.

*Maps of the truncated pants.* Cut each pair of pants along its seams into two congruent right-angled hexagons. Sides on cusps become ideal vertices. Remove the interiors of the neighborhoods $`A_c`$ of the short cuffs and cusps. A truncated side is then an arc of length $`1/2`$ perpendicular to the adjacent seams.

For each choice of which cuffs are short, the truncated hexagons depend continuously on the cuff lengths in $`[0,1/2]`$ or $`[1/2,B]`$. This includes length zero, where the equidistant side becomes horocyclic. All angles are right angles and all sides are smooth, of constant curvature varying continuously. The side lengths are bounded above, and they are bounded away from zero because every seam still crosses part of the standard neighborhood at each end. So the truncated hexagons form a compact family of curvilinear right-angled hexagons. Near a given one, the others are images of it under maps close to the identity in finitely many charts, including charts at the corners. By compactness there are a constant $`C_S`$ and for each truncated hexagon a $`C_S`$-Lipschitz homeomorphism to one fixed right-angled hexagon, the one with three alternate sides of length $`1/2`$. It takes seams to seams and cuff sides to cuff sides, with constant speed on the cuff sides. Using mirror images on the two hexagons gives a $`C_S`$-Lipschitz homeomorphism from each truncated pair of pants to a model pair of pants, with constant speed on every boundary curve.

*Cylinders at the cuffs.* These maps need not agree at the cuffs. We make room for the difference. Let $`\widehat S`$ be obtained from $`S`$ by cutting along each cuff that is not short and inserting a product annulus $`c\times[0,1]`$. Let $`\widehat X_P`$ be obtained from the model pairs of pants by inserting a product annulus $`c\times[0,1]`$ between the two sides of each interior cuff and attaching a half-open cylinder $`c\times[0,1)`$ to each boundary cuff. Let $`\kappa:\widehat X_P\to X_P`$ collapse every one of these cylinders to its cuff by the projection $`(x,s)\mapsto x`$, and be the identity on the pairs of pants.

On the truncated pairs of pants define $`h:\widehat S\to\widehat X_P`$ by the maps above. At each cuff $`c`$ use the foot coordinate $`x`$ modulo 1 and a transverse coordinate $`s`$, on the inserted annulus or on $`A_c`$. The maps already defined on the two boundary curves are rotations $`x\mapsto x+\theta_L`$ and $`x\mapsto x+\theta_R`$ in this coordinate. Choose a real number $`\theta`$ congruent to $`\theta_R-\theta_L`$ modulo 1 and put $`h(x,s)=(x+\theta_L+s\theta,s)`$. At a cusp put $`h(x,s)=(x+\theta_L,s)`$ with $`0\le s\lt1`$. Then $`h`$ is a homeomorphism for every choice of the numbers $`\theta`$. Different choices differ by Dehn twists. At a cuff that is not short choose $`\theta\in[0,1)`$. At a short cuff choose $`\theta=-N_c+\tau`$ with $`\tau\in[0,1)`$.

*The homeomorphism and the path.* The projection $`\widehat S\to S`$ collapsing the inserted annuli is homotopic to a homeomorphism. So is $`\kappa`$, as a map to $`X_P`$, with the homeomorphism onto the interior of $`X_P`$ if there are punctures. To see this take collars of the cuffs in the pairs of pants. A collar together with the cylinder next to it is again a product of the circle with an interval, and collapsing the cylinder is a weakly monotone map in the transverse direction. The straight-line homotopy in that direction, with the circle coordinate and the outer ends of the collars fixed, takes it to a strictly monotone one. At a puncture the target is a half-open collar of the boundary cuff. Composing these homeomorphisms with $`h`$ gives $`f`$.

Let $`\widehat\gamma`$ be the path in $`\widehat S`$ obtained from $`\gamma`$ by adding a segment $`\lbrace x\rbrace\times[0,1]`$ at each crossing of a cuff that is not short, and put $`\gamma^*=\kappa(h(\widehat\gamma))`$. It is freely homotopic to $`f(\gamma)`$ in $`X_P`$. The part of $`\gamma`$ outside the sets $`A_c`$ has image of length at most $`C_S\ell_\rho(\gamma)=O(T)`$. Each of the $`O(T)`$ crossings of a cuff that is not short adds a path along the cuff of length at most 1.

An excursion is mapped by $`\kappa h`$ into the cuff $`c`$ of $`X_P`$, which has length 1, so the units agree. A returning excursion becomes a path with lifted displacement $`\pm w`$. An excursion of winding $`w`$ from left to right becomes one with displacement $`w+\theta=w-N_c+\tau=w'+\tau`$. Replace each of them by the segment along the cuff with the same endpoints and displacement. ∎

## 4. The upper bound

Set $`R=T^{1/4}=K^{1/8}`$ and mark the segments whose excursion has $`w>R`$ or $`|w'|>R`$. By Lemma 1 there are $`O(\sqrt{K/R})=O(T^{7/8})`$ marked segments, each of length $`O(T^2)`$. The other $`O(T)`$ segments have length at most $`R+1`$, so the unmarked part of $`\gamma^*`$ has total length $`O(T^{5/4})`$.

The projection lemma applies to the closed path $`\gamma^*`$ in $`X_P`$, where the cuffs are finitely many fixed closed geodesics. It shows that the geodesic representative of $`f(\gamma)`$ has $`O(T^{7/8})`$ disjoint intervals which can be omitted, that some positive length and at most $`O(T^{5/4})`$ in total remains, and that each omitted interval is homotopic with fixed endpoints to a cuff segment of length $`O(T^2)`$ with two paths of bounded length attached. These are the hypotheses of the counting lemma for the fixed surface $`X_P`$, with a single component and with

```math
U=K/2=T^2/2.
```

If $`X_P`$ is closed, the lemma has an additional assumption, which holds because the number of components is 1. So the possible classes $`f(\gamma)`$ on $`X_P`$ number at most

```math
\exp\left(\pi\sqrt{2qU}+o(T)\right)=\exp\left(\pi\sqrt{qK}+o(\sqrt K)\right).
```

If $`f(\gamma)=f'(\gamma')`$ on the same $`X_P`$, then the homeomorphism $`(f')^{-1}f`$ takes $`\gamma`$ to $`\gamma'`$. Summing over the finitely many $`P`$ bounds the number of orbits under all homeomorphisms. This proves

```math
\limsup_{K\to\infty}\frac{\log O(K,S)}{\sqrt K}\le\pi\sqrt q.
```

## 5. The lower bound

For closed $`S`$ the matching lower bound is [Aougab and Souto, Theorem 1.1](https://arxiv.org/pdf/1606.06067v1#page=1). It is also part of the [lower-rate note](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/LOWER.md), §1.

Suppose $`S`$ has $`b\ge1`$ punctures. For arbitrarily large primes $`m`$ and every $`\delta>0`$, §§2–4 of that note produce at least $`c\,e^H/H`$ topological types of primitive nonperipheral curves on $`S`$ with

```math
J\le A_mH^2,\qquad A_m=\frac{1}{2\pi^2(q-b/m)}+\delta,
```

for all large $`H`$, where $`c>0`$ depends on $`m`$, $`\delta`$ and $`S`$. Take $`H=\sqrt{K/(2A_m)}`$. Then $`\iota=2J\le K`$ and

```math
\liminf_{K\to\infty}\frac{\log O(K,S)}{\sqrt K}\ge\frac{1}{\sqrt{2A_m}}.
```

Let $`\delta\downarrow0`$ and $`m\to\infty`$. The right side tends to $`\pi\sqrt q`$. With §4 this proves (1). ∎

## Remark on powers

If powers are allowed and one counts the minimal number of transverse self-crossings of generic representatives, the limit does not change. A class $`\alpha^j`$ with $`\alpha`$ primitive has at least $`j^2J(\alpha)`$ crossings, and at least $`j-1`$. So at most $`O(K)`$ exponents occur, and each contributes at most as many types as $`j=1`$.
