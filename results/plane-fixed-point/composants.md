# Movement between composants in a minimal plane fixed-point counterexample

OpenAI Codex and Cinna Davis · 27 December 2026

[Scottish Book problem 107](https://github.com/1337isnot1337/solved-conjectures/issues/3054) asks whether every continuous self-map of a nonempty compact connected plane set with connected complement has a fixed point. We give a necessary condition on a minimal counterexample. It implies the planar case of [Question 1 of Hagopian, Marsh and Prajs](https://webpages.csus.edu/mmarsh/fpfhomeo.pdf#page=6). Their general Question 1 and their fixed-point question for the plane remain open here.

## Statement

A continuum is a nonempty compact connected metric space. Write $`T(H)`$ for a compact plane set $`H`$ together with all its bounded complementary components. In an indecomposable continuum $`X`$, the composant of $`x`$ is the union of the proper subcontinua containing $`x`$. Different composants are disjoint.

Use the standing hypothesis of Section 5.1 of [Blokh, Fokkink, Mayer, Oversteegen and Tymchatyn](https://arxiv.org/pdf/1004.0214), abbreviated below as BFMOT. In particular $`f`$ is a perfect continuous map of the plane without fixed points in $`T(X)`$, and $`X`$ is minimal among continua $`H\subseteq X`$ satisfying $`f(H)\subseteq T(H)`$. Their Theorems 6.1.4 and 6.2.1 give an indecomposable continuum $`X=\partial T(X)=f(X)`$ and a dense negative outchannel. The boundary $`X`$ may separate the plane.

**Theorem.** Under these hypotheses the set

```math
 \{x\in X : x\text{ and }f(x)\text{ belong to the same composant of }X\}
```

is meager in $`X`$.

**Corollary.** Let $`g`$ be a fixed-point-free continuous self-map of an indecomposable plane tree-like continuum $`Y`$. If $`g`$ sends a nonmeager set of points into their own composants, then some nonempty proper subcontinuum $`L`$ satisfies $`g(L)=L`$.

Indeed all subcontinua of $`Y`$ are tree-like and nonseparating in the plane. Extend $`g`$ continuously to the plane, for example by extending its coordinates and then making the extension the identity outside a large disk by a cutoff. This gives a proper and hence perfect extension, without affecting $`g`$ on $`Y`$. If $`g(H)\subseteq H`$ for a proper subcontinuum $`H`$, the intersection of its successive forward images is such an $`L`$. Otherwise $`Y`$ already satisfies minimality, since $`T(H)=H`$ for each $`H\subseteq Y`$ that is a continuum.

To check the small-neighborhood hypothesis in BFMOT, choose a compact neighborhood of $`Y`$ on which the extension moves every point by at least some $`b>0`$. The filled sets $`T(Y)_\eta`$ of Definition 4.4.10 shrink to $`Y`$ as $`\eta`$ decreases to zero. Indeed any point off $`Y`$ can escape to infinity along a path a positive distance from $`Y`$, avoiding all sufficiently small chords with endpoints in $`Y`$. This works for nearby points as well. By Corollary 4.4.2 all KP-chords contained in $`T(Y)_\eta`$ then have diameter less than $`b`$ for $`\eta`$ sufficiently small, so each misses its image. One can use the spherical metric throughout. The theorem now contradicts the nonmeagerness hypothesis.

In particular the corollary applies to maps preserving every composant, even with preservation interpreted as mapping into itself. It need not follow that the restriction to $`L`$ preserves the composants of $`L`$.

## The crossing facts

Put $`U=\mathbb C\setminus T(X)`$. We use the [two-piece argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/plane-fixed-point/two-pieces.md) in the following two forms.

1. For a residual set of $`x`$, every irreducible subcontinuum joining $`x`$ to $`f(x)`$ is indecomposable.
2. Suppose $`d_j`$ are crosscuts shrinking to $`w\in X`$, their shadow closures contain $`X`$, and their variations are negative. It is impossible to have, at **both** endpoints $`z`$ of every $`d_j`$, intersecting subcontinua $`A,B`$ of $`X`$ with
   $`z\in A`$, $`f(z)\in B`$ and $`d(f(z),A),d(z,B)`$ bounded below by one positive constant independent of $`j`$.

In the second form one uses the separation and trimming proof directly on $`d_j`$. Its last contradiction is between a negative winding number and a winding number equal to 0 or 1. Only smooth interior points of the crosscuts are needed. All crosscuts below are chords of the Kulkarni–Pinkall partition, called KP-chords in BFMOT. Include their endpoints when taking compact unions.

Here are the strip properties we will use. Fix the dense negative outchannel of BFMOT. A chord crossing it essentially cuts off a shadow in $`U`$ containing a tail of the external ray of that prime end. The closure of this shadow contains all of $`X`$. By Lemma 4.4.8, for every $`x\in X`$ there is a defining chain $`c_j`$ of such chords tending to $`x`$. We can work beyond a fixed starting chord of the negative outchannel. The chords there crossing the channel essentially have negative variation, by Definition 5.1.1 and Theorem 6.2.1.

By Lemma 6.1.2 the cells along this outchannel form a narrow strip in $`U`$. In particular one can join interior points of two sufficiently deep essential chords along that strip. Each point of the strip is in a KP cell carrying a chord crossing the channel essentially, possibly the chord itself. We need the following size control. If $`u_j`$ lies in the shadow of $`c_j`$ and stays a positive distance from $`c_j`$, the cells containing $`u_j`$ have diameters tending to zero, by Proposition 4.4.4. Thus such a point on the strip can be joined in $`U`$ to an interior point of an essential chord in the same cell by a path of diameter tending to zero. Indeed a cell is the hyperbolic convex hull in a complementary disk of its points of contact with $`T(X)`$, with those contact points omitted. It is connected by arcs in that disk. At a shared edge one can use the cell given by the strip description.

For clarity, consider the two defining chains used below, shrinking to $`x`$ and to a point outside $`K`$, respectively. Both really do have their deep chords in the strip of Lemma 6.1.2. Choose the starting chord $`g`$ sufficiently far down a third defining chain tending to a different point, so $`g`$ stays away from both limits. We may take $`g`$ in $`\mathrm{KP}_\eta`$ beyond the original start. Its shadow lies in $`T(X)_\eta`$ by Definition 4.4.10. For either of the first two chains the cells carrying its chords shrink in diameter. Indeed given any small size bound, take an auxiliary chord far enough down the third chain for Proposition 4.4.4 to apply with that bound. All sufficiently late chords of the chain in question lie in the auxiliary shadow by equivalence of chains, and stay a definite distance from the auxiliary chord. The proposition now gives the desired estimate. Hence their cells stay in the shadow of $`g`$, since they meet it and cannot cross $`g`$ or $`T(X)`$. They satisfy both containment requirements in the strip description.

## Choosing a point and a continuum

For a residual set of $`x`$, the composant of $`x`$ contains neither a triod nor a plane-separating subcontinuum. Here a triod has a subcontinuum whose removal leaves a union of three disjoint nonempty relatively open sets. There are only countably many composants containing triods by [Moore's theorem](https://uts.nipissingu.ca/loganh/UncountableCollections.pdf#page=7). There are only countably many containing separating subcontinua as well. Choose one such subcontinuum in each and a bounded complementary domain of it. These domains are disjoint. A bounded complementary domain of a subset of $`X`$ misses $`X`$, since it misses $`U`$ and is open, and $`X=\partial U`$. Thus two of the chosen domains would have to coincide if they met, which is impossible since their boundaries lie in disjoint composants. Use a rational point in each domain. Finally each composant is meager. It is a countable union of proper subcontinua, obtained by taking the components through its base point after deleting basic open sets. Proper subcontinua of an indecomposable continuum are nowhere dense.

Write $`\mathcal C(X)`$ for the compact hyperspace of subcontinua with the Hausdorff metric. At a residual set of $`x`$ we have the following approximation property. For any $`K\in\mathcal C(X)`$ containing $`x,f(x)`$ and any $`p_j\to x`$ in $`X`$, there exist $`N_j\to K`$ in $`\mathcal C(X)`$ containing $`p_j,f(p_j)`$. To see this, use a countable basis of closed balls in the hyperspace, with arbitrarily small such balls containing each point in their interiors. For each ball the set of $`p`$ for which the ball contains a continuum through $`p,f(p)`$ is closed, by compactness. Discard the boundaries of all these closed sets. For the remaining $`x`$, membership persists in a neighborhood, giving the approximation property.

Suppose the set in the theorem is nonmeager. Choose $`x`$ in it satisfying the two residual conditions just established and the first crossing fact. Put $`y=f(x)`$. Take a proper continuum $`K`$ irreducible between $`x`$ and $`y`$. It is nondegenerate and indecomposable. All subcontinua lying in its composant in $`X`$ are atriodic and nonseparating. In particular any two of them meeting each other have connected intersection. This follows from the plane separation theorem of Janiszewski, or from Čech Mayer–Vietoris and Alexander duality applied to their nonseparating union.

## The image must contain the connection

Suppose $`K\not\subseteq f(K)`$. We also have $`f(K)\not\subseteq K`$, by minimality. Now $`f(K)`$ is proper and meets $`K`$ at $`y`$, so both lie in the same composant of $`X`$. Their intersection is a proper subcontinuum of $`K`$, hence nowhere dense in $`K`$. Choose

```math
 w\in K\setminus f(K),\qquad f(w)\notin K,
```

with $`w`$ in a different composant of **$`K`$** from $`y`$. This is possible since the second condition defines a nonempty relatively open subset of $`K`$, and a composant of $`K`$ is meager there. In particular the only subcontinuum of $`K`$ containing $`w,y`$ is $`K`$. We have $`w\ne x,y`$ since $`f(x)=y\in K`$.

Take the chain $`c_j\to x`$ from the crossing facts, oriented from $`a_j`$ to $`b_j`$ with the shadow on the left. By the approximation property choose continua $`H_j^a,H_j^b`$ in $`X`$ tending to $`K`$ and joining each endpoint to its image. Choose closed disks $`D_j`$ about $`y`$ shrinking to $`y`$ and containing $`f(c_j)`$. Form

```math
 S_j=H_j^a\cup H_j^b\cup c_j\cup D_j,
 \qquad F_j=T(S_j).
```

Then $`S_j\to K`$ and $`F_j\to K`$. For the latter assertion, any point outside the nonseparating $`K`$ can escape to infinity by a path a positive distance from $`K`$, as can all nearby points. This excludes every limit point of $`F_j`$ outside $`K`$.

**The shadow side next to the interior of $`c_j`$ is trapped in $`F_j`$.** To verify this, fix $`j`$ large enough that $`D_j`$ misses $`c_j`$. At a smooth interior point $`v`$ take an exterior junction as in the two-piece proof. Run along $`f(c_j)`$, back from $`f(b_j)`$ to $`b_j`$ close to $`H_j^b`$, backwards along $`c_j`$ with a tiny detour into the shadow at $`v`$, then from $`a_j`$ to $`f(a_j)`$ close to $`H_j^a`$. The approximating paths exist in arbitrarily small connected neighborhoods and can miss the junction. The winding number at $`v`$ is the negative variation. At a nearby point on the shadow side beyond the detour the winding is one less, since the reverse traversal puts the shadow on the right. In particular it is nonzero. If this point could escape off $`S_j`$, the detour and the widths of approximation could be chosen so small that the loop misses the entire escape path, a contradiction. This applies to points in a local half-disk on the shadow side. The same conclusion holds along the open chord, which misses the rest of $`S_j`$.

**Finding a second crossing.** Choose a point of $`X\setminus K`$ and an essential chord $`e_j`$ sufficiently deep in the shadow of $`c_j`$ close to that point, disjoint from $`F_j`$. This uses Lemma 4.4.8 at that point and equivalence of the defining chains. Join interior points of $`c_j,e_j`$ in the strip. After the last contact with $`c_j`$ the path runs in its shadow. It starts this portion inside $`F_j`$ and must hit $`D_j`$ before leaving $`F_j`$, since $`\partial F_j\subseteq S_j`$ and the path is in $`U`$. The segment up to its first such hit, including the last contact with $`c_j`$, is a continuum in $`F_j`$ tending to $`K`$. Indeed every Hausdorff limit is in $`K`$ and contains both $`x`$ and $`y`$, which determine $`K`$ by irreducibility.

Choose points $`u_j`$ of these segments tending to $`w`$. The strip size control supplies essential chords $`d_j\to w`$ in the same cells. They lie in $`F_j`$, including their endpoints. In fact the short paths in the cells and the open chords themselves are in $`U`$, stay away from $`c_j,D_j`$ and therefore cannot cross $`\partial F_j`$. They are on the shadow side of $`c_j`$ and have negative variation.

For either endpoint $`z_j`$ of $`d_j`$, take the component $`M_j`$ of $`X\cap F_j`$ containing $`z_j`$. It meets $`D_j`$. Indeed $`X\cap F_j`$ is a proper closed subset of $`X`$ for all large $`j`$, so boundary bumping forces $`M_j`$ to meet $`X\cap\partial F_j`$. A contact outside $`D_j`$ is on one of $`H_j^a,H_j^b`$, including the possibility of an endpoint of $`c_j`$. The entire corresponding continuum then belongs to $`M_j`$ and reaches $`D_j`$. Every limit of $`M_j`$ is thus a subcontinuum of $`K`$ through $`w`$ and $`y`$, so $`M_j\to K`$.

Pick $`p_j\in M_j`$ tending to $`x`$ and use the approximation property to find $`N_j\to K`$ containing $`p_j,f(p_j)`$. Now

```math
 A_j=M_j\cup N_j,\qquad B_j=f(M_j)
```

are intersecting subcontinua through $`z_j`$ and $`f(z_j)`$, respectively. They intersect at $`f(p_j)`$. They tend to $`K`$ and $`f(K)`$ respectively. The choice of $`w`$ gives uniform positive distances from the opposite endpoints. Doing this at both endpoints contradicts the second crossing fact. This proves $`K\subseteq f(K)`$.

## Pulling back the connection

The last step must allow even $`f(K)=X`$. First we find a point $`s\in K`$ such that every subcontinuum of $`X`$ containing $`s`$ and meeting $`X\setminus K`$ contains all of $`K`$.

In fact consider a subcontinuum $`H`$ of $`X`$ meeting both $`K`$ and its complement but not containing $`K`$. It is proper, so $`H\cap K`$ is a subcontinuum lying in a single composant of $`K`$. At most two composants of $`K`$ arise this way. Otherwise take three such $`H_i`$ meeting three different composants. They are disjoint. If two met, their union would be a proper continuum in the composant of $`x`$ meeting $`K`$ in a disconnected set. Now $`K\cup H_1\cup H_2\cup H_3`$ would be a triod with core $`K`$, in the same composant of $`X`$. This is impossible. Take $`s`$ in another composant of $`K`$.

Choose $`r\in K`$ with $`f(r)=s`$. For each positive integer $`n`$, let $`C_n`$ be the component through $`r`$ of

```math
 \{z\in K : d(f(z),K)\le 1/n\}.
```

For all sufficiently large $`n`$ this is the component of a proper closed subset, because $`f(K)`$ strictly contains $`K`$. By boundary bumping it reaches a point where the distance is $`1/n`$. Thus $`f(C_n)`$ contains $`s`$ and meets $`X\setminus K`$, so it contains $`K`$. By nested compactness the continuum $`K_1=\bigcap_n C_n`$ maps onto $`K`$.

Set $`K_0=K`$. Each subcontinuum of $`K`$ is acyclic by plane nonseparation and Alexander duality, and is atriodic. By [Davis's class W theorem](https://doi.org/10.1090/s0002-9939-1984-0728372-x), also recalled in [Nall's introduction](https://scholarship.richmond.edu/mathcs-faculty-publications/15/), every continuous surjection from a continuum onto any such target is weakly confluent. This means each subcontinuum of the target is the image of a subcontinuum of the domain. Apply this to $`f:K_i\to K_{i-1}`$ and the target subcontinuum $`K_i`$ to obtain $`K_{i+1}\subseteq K_i`$ with $`f(K_{i+1})=K_i`$, for every $`i\ge1`$. Then $`\bigcap_{i\ge0} K_i`$ is a nonempty continuum mapped onto itself by $`f`$, again by nested compactness. It lies in the proper $`K`$, contrary to minimality. This proves the theorem. ∎

The argument cannot start if at a typical point the only continuum joining $`x`$ to $`f(x)`$ is $`X`$. In that case there is no proper $`K`$ outside which to choose a deeper chord. The existence or exclusion of a counterexample moving points between composants is the remaining issue for this approach.
