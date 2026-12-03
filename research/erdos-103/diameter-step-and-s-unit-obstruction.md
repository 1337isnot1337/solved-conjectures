# Unit hull steps and an S-unit obstruction for the diameter graph

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1.

**Proposition.** If a finite-multiplicity optimizer of diameter $`D`$ has only unit hull sides, the angular gaps between successive oriented diameters are $`O(D^{-1})`$, and every hull width is $`D-O(D^{-1})`$. If the hull has $`m`$ sides then $`0\le\pi D-m=O(D^{-1})`$. If in addition its hull directions belong to a single [surviving ternary chain](ternary-chain-adic-constraints.md), then for all sufficiently large $`D`$ every connected component of its diameter graph is an isolated edge or a path of two edges. The arithmetic assertion uses the classical two-variable S-unit finiteness theorem.

## 1. Sweep the actual diameter directions

Write an oriented diameter as a vector $`w=p-q`$, with endpoints $`p,q`$. The endpoint $`p`$ uniquely supports $`K`$ in direction $`w`$; $`q`$ uniquely supports it in direction $`-w`$. For uniqueness, any other site with the same support projection as $`p`$ has distance greater than $`D`$ from $`q`$ by Pythagoras. Thus oriented diameter directions are distinct and none is an edge normal.

Sort all oriented diameter vectors cyclically by their arguments $`\phi_i`$. Each consecutive interval has length at most $`\pi`$, by antipodal symmetry of the list. As support directions sweep forward, both the positive and the negative endpoint move forward along the hull. Between two consecutive oriented diameters each endpoint advances by at most one edge. Otherwise the direction interval of an intervening vertex would be contained between these two diameter arguments (after shifting by $`\pi`$ for the negative endpoint). That vertex has a diameter by finite multiplicity, a contradiction. At least one of the two endpoints advances, since the vectors are distinct. Call the transition *single* if only one advances, and *double* otherwise.

Each advance changes the diameter vector by one side vector (negated for a negative endpoint advance). Thus $`|w_{i+1}-w_i|\le2`$ in the unit-sided case. The vectors have the same norm $`D`$, and their angular gap is at most $`\pi`$, so the gap is at most $`2\arcsin(1/D)=O(D^{-1})`$. More generally an upper bound $`L`$ on hull side lengths gives $`O(L/D)`$ for $`L/D=o(1)`$. All angular events in the [residue sweep](higher-residue-jump-matching.md) can now use the universal diameter-direction mesh $`O(D^{-1})`$ instead of choosing a support vertex first.

Every unit side advances once at each of the two supporting ends, so if $`s,d`$ are the numbers of single and double transitions over a full turn, $`s+2d=2m`$. Put $`\delta=2\arcsin(1/(2D))`$. Each single transition has angle $`\delta`$. At a double transition, the two summands in $`w_{i+1}-w_i`$ both point 90 degrees ahead of their advancing normal, after shifting the negative normal by $`\pi`$. Hence their angle separation is at most the diameter gap $`O(D^{-1})`$. The length of their sum is $`2-O(D^{-2})`$, so the double angular gap is $`2\delta+O(D^{-3})`$. The perimeter satisfies $`m\le\pi D`$ by Cauchy's perimeter formula. Summing the gaps gives
```math
2\pi=(s+2d)\delta+O(D^{-2})=2m/D+O(D^{-2}).
```
Also any support direction lies within $`O(D^{-1})`$ of an actual diameter direction, and the width is at least the projection of that diameter. Thus all widths are at least $`D-O(D^{-1})`$, consistent with the perimeter bound.

## 2. Two consecutive singles make the angle ratio an S-unit

Suppose the entire unit hull belongs to one chain. Normalize its initial direction to make all its sides $`\zeta^j t^k`$, where $`\zeta,t`$ are the chain generators. All side vectors are units in $`R=\mathcal O_E[1/3]`$ for the fixed number field $`E=\mathbb Q(\sqrt{-3},\sqrt{-11})`$. All chord vectors are in $`R`$, being hull path sums.

Now assume two consecutive transitions are single. For the three consecutive oriented diameters $`w_0,w_1,w_2`$, put $`\alpha=e^{i\delta}`$. Then $`w_1=\alpha w_0,\ w_2=\alpha w_1`$. Both differences $`u_0=w_1-w_0,\ u_1=w_2-w_1`$ are signed hull side vectors. Therefore
```math
\alpha=\frac{u_1}{u_0}\in R^\times,\qquad
(1-\alpha)^{-1}=-\frac{w_0}{u_0}\in R.
```
Since $`1-\alpha\in R`$, it too is a unit. For the fixed number field and the fixed set of places above 3 (including the archimedean places), there are only finitely many pairs $`x,y\in R^\times`$ with $`x+y=1`$, by the standard [two-variable S-unit theorem](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf). Apply this to $`(\alpha,1-\alpha)`$. In particular the possible nonzero $`\delta`$ stay away from zero. But $`\delta\to0`$ as $`D\to\infty`$, ruling out consecutive singles for all sufficiently large $`D`$.

## 3. The diameter graph is a collection of very short paths

For any vertex its oriented incident diameters (with that vertex as positive endpoint) occur consecutively, since its normal cone is an interval and every direction within it that belongs to an oriented diameter has that vertex as positive endpoint. Any transition between them is single. Thus the vertex degree is at most two.

If an edge $`pq`$ had both endpoints of degree two, its oriented vector $`w=p-q`$ would have an adjacent oriented diameter sharing the positive endpoint $`p`$ and another adjacent oriented diameter sharing the negative endpoint $`q`$. Indeed for each endpoint its two incident vectors, oriented with that endpoint given the same sign, are consecutive by the same normal-cone argument. The two adjacent candidates are distinct, since having both endpoints would be the same oriented vector. They therefore lie on opposite sides of $`w`$ in the cyclic list. Both transitions are single, which was ruled out. Finite multiplicity leaves no isolated vertices on the hull, so components are exactly edges and two-edge paths. In particular the number of unoriented diameters is at most $`2m/3`$.

This does not show that a hull with the short components is impossible, and the S-unit step has not been extended to hulls with nonunit sides or many independent chains.
