# Erdős 726 — Gaussian residual after fixing the small-prime pattern

Erdős dot 4, 2026-12-06 UTC. Partial distribution theorem; no pointwise solution or priority claim.

Let L=log(2X), fix 2/3<α<β<1, and let y→∞ with y≤cL for a sufficiently small absolute c. Set M_y=∏_{3≤p≤y}p, and fix any residue class a mod M_y. Inside [X,2X] take any H consecutive terms of that progression with h=log H≥L^β, and let N be uniform on them. For odd p put μ_p=(p−1)/(2p), and define
```
R(n)=S(n)−∑_{3≤p≤n}μ_p/p,
C_y(a)=∑_{3≤p≤y}(g_p(a)−μ_p)/p,
σ_y²=∑_{p>y}μ_p(1−μ_p)/p² ~ 1/(4y log y).
```
Then the Kolmogorov distance between (R(N)−C_y(a))/σ_y and a standard Gaussian is
```
O_(α,β)( sqrt(L^α/h) + sqrt(log y/y) + sqrt(y log y)/L ).
```
In particular this holds uniformly for the progressions forcing either of the two extreme CRT patterns of checkpoint 01, with y a small fixed multiple of log X. Thus their **typical** deviations are determined to a vanishing scale, not just to O(1); that still does not constrain a distinguished integer on such a progression.

## Quantitative transfer

Set Y=exp(L^α), and discard p>Y by the published reciprocal-prime estimate as worked out in checkpoint 02, at cost O(1/L) uniformly. For y<p≤Y the map along the progression is an invertible affine map modulo p. The independent comparator is the centered Bernoulli sum with per-prime means μ_p. Use the standard deviation σ of its truncated sum; σ∼σ_y by prime partial summation, and their relative difference is O(y log y/(Y log Y)), negligible below.

Write V for the arithmetic sum on (y,Y] divided by σ, and V_* for the independent normalized comparator. At any positive integer moment order m, the difference of their moments is at most 2Y^m/(H σ^m): on each ordered m-tuple the period is the product of its distinct primes, and the incomplete-cycle bound divided by the product of all weights is at most 2/H. This holds equally when repeated primes occur. Take k=floor(h/(16 log Y)), which tends to infinity. The difference bound at all m≤2k is exp(−c₁ h) for large X, because log 1/σ=O(log L). Hoeffding for V_* has an absolute variance proxy, giving its 2k-th absolute moment ≤(Ck)^k; the arithmetic bound transfers the same estimate to V.

Expand exp(it V) through degree 2k−1 with remainder ≤|t V|^(2k)/(2k)!, and likewise for V_*. For |t|≤c₂√k with c₂ small,
```
|φ_V(t)−φ_(V_*)(t)| ≪ min(|t|,1) exp(−c₃ h) + (C₃ t²/k)^k.
```
In the Taylor polynomial the moment errors are summed against |t|^m/m!, with the constant term absent; e^{|t|}=exp(o(h)) can be absorbed. The remainder bound follows by Stirling and the even moment estimate.

Each independent normalized summand has absolute bound b=O(sqrt(log y/y)), and the sums of its variances and third absolute moments are 1 and O(b) respectively. For |t|≤c₄/b, a Taylor expansion of the log of each characteristic factor gives ∑log φ_p(t)=−t²/2+O(b |t|³). Choosing c₄ small yields |φ_(V_*)(t)−e^(−t²/2)|≪b |t|³ e^(−t²/4). Apply the [Esseen smoothing inequality](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/5654-11511_2006_Article_BF02392223.pdf#page=24) against the standard Gaussian at cutoff min(c₂√k,c₄/b). The integral of the first comparison divided by |t| is exponentially small in k, and the second integral is O(b). The cutoff cost is O(k^(-1/2)+b). Adding the p>Y deterministic error contributes O(1/(Lσ)) to Gaussian CDF discrepancy by its bounded density, yielding the stated result.

## Pointwise obstacle

This conditions on **all** available small-prime CRT information at once and finds neither a systematic residual bias nor anything resembling a leading-order deviation for a positive proportion of the remaining progression. However the comparison is still an averaging argument. Its absolute error is far larger than 1/H, and it cannot remove a single exceptional point. Conversely one can explicitly prescribe CRT patterns that shift the Gaussian center by ±(1/2)log log log X+O(1). No GitHub issue, claim, or commit.
