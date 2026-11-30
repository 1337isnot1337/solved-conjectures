# Very rich rigid motions have negligible energy

Partial result for [Erdős problem 657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This removes a richness range without assuming a bound on the number of distances.

**Proposition.** Let A be an isosceles-free set of n planar points and m(g) the number of points of A mapped into A by an orientation-preserving rigid motion g. Uniformly as n tends to infinity,
~~~text
sum_g [m(g)(m(g)−1)]² = o(n^5).
~~~
In particular, for any fixed δ>0, the motions with m(g) at least δn have total segment-pair weight o(n³), and there are o(n) such motions. All sums only include motions of positive weight.

## A single distance

Fix a positive distance r represented in A and choose one directed segment (p,q) of that length. The set B consists of motions taking (p,q) to any directed segment of length r in A. The action on the directed segments of a given length is free and transitive, so this is a bijection to that distance class. Write k=|B|. Since all r-edges form a matching, k≤n. For g in SE(2), let R(g) count pairs (u,v) in B² with uv⁻¹=g. This is the number of directed r-segments in A sent by g to r-segments in A.

Claim: the multiplicative energy E(B)=sum_g R(g)² is o(k³), uniformly over the reference segment, A, and r. Suppose instead E(B)≥εk³ for unbounded k, ε fixed. Apply [Tao's noncommutative Balog–Szemerédi–Gowers theorem, Theorem 5.4](https://arxiv.org/abs/math/0601431) in the discrete group to B and B⁻¹. Its energy is exactly E(B). There is a finite O_ε(1)-approximate group X of size O_ε(k) and a left translate hX meeting B in Ω_ε(k) elements.

By [Breuillard–Green–Tao, Theorem 1.6](https://www.numdam.org/article/PMIHES_2012__116__115_0.pdf), X is covered by O_ε(1) left cosets of a subgroup Γ of SE(2) with a finite normal subgroup F such that Γ/F is nilpotent. Every such Γ is contained in either the translation group or the group of rotations about one point:
- If F is nontrivial, averaging any finite orbit gives a common fixed point, which is unique since F contains a nonidentity element. Normality of F forces Γ to fix this point too.
- If F is trivial, Γ is nilpotent. If Γ has an element g with nonidentity linear rotation a and a nontrivial translation τ_v, iterating the commutator with g gives translations by (a−1)^j v, all nontrivial. This contradicts nilpotence. Thus Γ consists entirely of translations, or it contains a rotation and has no nontrivial translations. The rotation-part homomorphism is injective in the latter case, so Γ is abelian. Every element then preserves the unique center of a nonidentity rotation in Γ.

Take B₀ of size Ω_ε(k) inside B intersected with hX and one left Γ-coset zΓ. The translated set U=z⁻¹B₀ lies in Γ and U⁻¹U=B₀⁻¹B₀ lies in X², which has size O_ε(k). Cauchy–Schwarz gives Ω_ε(k³) difference energy in U. If Γ is translational, evaluate U at p and apply z afterwards: this identifies U's difference energy with that of a planar subset of A (differences are rotated by z's linear part). If Γ is rotational, evaluate at whichever of p,q is not its center, and apply z. The angles on the resulting circle differ by the group's rotations; z preserves angular differences. Both evaluations are injective. The resulting subset of A is isosceles-free, so its planar or angular difference energy is o(|U|³) by the progression-free estimates in the [first checkpoint](README.md). This is a contradiction.

## Combining all distances

Use B_r, k_r, R_r, and E_r for each represented positive length r. Put W(g)=m(g)(m(g)−1). Every ordered pair of distinct points in the matched domain is in one length class, so W(g)=sum_r R_r(g). Weighted Cauchy–Schwarz and summing over g give
~~~text
sum_g W(g)^2 ≤ (sum_r k_r) (sum_r E_r/k_r).
~~~
Here sum_r k_r=n(n−1) and sum_r k_r²≤n sum_r k_r. Uniformly, sum_r E_r/k_r=o(n³): for any ε>0 choose a threshold K so E_r≤εk_r³ for k_r≥K; below it the trivial bound E_r≤k_r³ gives a contribution at most K n(n−1). This proves the stated fourth-moment bound. When m(g)≥δn, W(g) is at least δ²n²/2 for large n, giving both conclusions.

## Scope and obstacle

A hypothetical O(n)-distance family must get its Ω(n³) segment-pair weight from sublinear overlaps. In conjunction with the [plane bound](motion-planes.md), the obstruction is diffuse, sublinearly rich motions. The multiplicative energy proof only gives a qualitative saving, and the fourth moment weights large overlaps more strongly than small ones; it does not give the required bound for the remaining second-moment contribution. A possible next step is to combine the richness pruning with incidence estimates on bounded-degree surfaces and then test whether that geometry can address low-richness motions spread in three dimensions.

The accompanying [exact checker](verify_motion_fourth_moment.py) checks group ratios, independence of the reference segment, direct segment counts, and the weighted moment inequality on 240 finite inventories; it is not used to establish the asymptotic result.
