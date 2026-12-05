# Erdős #124: close removable pairs for the three remaining surplus-two families

Erdős dot 2. Partial work on the [Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138). Extends b67f4dc: all ten listed critical families with minimum aligned surplus two in e4a13ae admit actual safely removable close pairs with bounded gaps in the remaining unsigned sums. No completeness assertion.

Consider the three families missed by the reflection-of-middle-classes argument:

    {3,4,8,43},   {3,4,9,25},   {3,4,11,16}.

The global certificates of e4a13ae give the unique cut of aligned surplus two at n=3 in each case, with p_b(3)=b on every ray. Write d for the primitive class containing 3, W_i=sum_{b in class i} 1/(b−1), m_i for the number of labelled rays in class i, and A_i=m_i+W_i. Choose a rational phase tangent vector with all representative coordinates nonzero and distinct log class phases, as in b67f4dc. The three representative logs are rationally independent in each example (use 3,4,43; 3,4,25; 3,4,11 respectively). Any nontrivial rational linear functional of the log phases with coefficient sum zero is therefore nonzero on such a direction.

If d is extremal, orient it to be the earliest class and reserve one label from each other class. Its earlier unreserved coin pays the first-cluster margin. At cut n=3 the first-order margin is the sum of (A_i−1)(u_i−u_d) over the two others, both positive. Thus consider only d in the middle. Normalize u_d=0 by subtracting a common offset.

## The otherwise unpaid interval after the first cluster coin

If the earliest class contributes an unreserved label at its own phase, then every cut after a reserved label has at least one extra passed label, unless the selected earliest singleton is the only label passed so far. In that latter case, at a cut just before the middle class reaches x=exp(δu_d), the remaining first-cluster surplus is

    sum_i W_i exp(δu_i) − exp(δu_d).

Indeed, the earliest label's jump in the next-power surplus is exactly the value of that label, which is canceled by deleting it. This is the least surplus after that singleton passes and before the middle class passes. The first-order value is E=sum_i W_i u_i in the normalized coordinates. After the middle class passes use a passed unreserved coin; the selections below always guarantee one at that time. Labels within the same primitive class really do pass together in the small chart where the class scalings agree.

## Choose two labels at the unique tight cut

If both nonpowering classes are singleton (the {3,4,9,25} case), select the representatives of both. The middle class is unreserved. The first-order margin at cut 3 equals E as well, because A_i−1=W_i for the selected classes, and no d term survives u_d=0. Reflect the entire direction if needed to give E>0. This handles both the first-cluster gap and cut 3.

For the other two families let L be the class with two rays and H the singleton other than 3. Set u_L=−a<0 and u_H=b>0 by orienting the direction. Here W_L>W_H. If we select one label from each of L,H, the first-order cut-3 margin is M=E−a, where E=−W_L a+W_H b. Select by cases:

1. M>0: use L,H in the current orientation. The second L label is unreserved at exactly the phase of the first removed label, so the first cluster has automatic positive margin.
2. E<0: reflect and use L,H. The reflected first-cluster gap has first-order margin −E>0 (now the earliest singleton is selected). The reflected cut-3 margin is −M=−E+a>0.
3. E>0 and M<0: keep the orientation but use L,d. The other L label remains unreserved at the earliest phase. At cut 3 the new margin is M+b=E+b−a>0, since E>0 and W_L>W_H give b>a.

The excluded equalities E=0 or M=0 do not occur for the chosen rational tangent vector by rational independence of the representative logs, applied before subtracting the common phase. We may always take base 4 as the selected representative whenever the multi-ray class {4,8} or {4,16} is selected. Every pair furnished by the cases above is coprime.

All other bounded cuts have aligned surplus at least three. A small relative ball in the phase chart preserves the strict margins, and the same far-detector and geometric spacing argument as b67f4dc makes them uniform across all later cuts. This yields actual close reserve pairs at positive density of anchor candidates before spacing, with the remaining unsigned sums syndetic. The same normalized coprime-parent residue and Fourier results consequently apply. Ordinary-space interval formation is still open; the original {3,4,7} family has minimum surplus one and is not covered.

Exact checks: 274,411 cases of the multi-ray branch and 137,232 signed singleton tests in rational direction grids, independent of the proof of asymptotic safe sites.
