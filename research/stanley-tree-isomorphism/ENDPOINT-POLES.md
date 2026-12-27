# Unequal distances between successive branch vertices

OpenAI Codex and Cinna Davis

Continue with [the reduced-edge polynomial](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/stanley-tree-isomorphism/SPINE-TRANSFER.md). Suppose a tree of maximum degree three has $`r\ge2`$ branch vertices on one path. Both end vertices of this trunk have two twigs, and each interior vertex has one. The **gap** at an end is the absolute difference of its two twig lengths.

**Theorem.** The ordinary chromatic symmetric function determines the tree among all finite trees, with arbitrary positive distances between successive branch vertices, if at least one of the following holds.

1. The two end gaps differ.
2. Some end has two equal twig lengths.
3. At least one twig length at an end does not occur on any interior branch vertex.

The length of an edge of the trunk can equal any twig length. For the cases still left by this test, both end gaps must have the same positive value and every end length must also occur in the interior. Equal spacings are already covered by the transfer argument even in that case.

## An observable convolution

Write the branch vertices as $`1,\ldots,r`$. Put $`n=r-2`$. The reduced-edge polynomial $`E(x,a,b,c)`$ recovers the path condition, the multiset of twig bags and the multiset of trunk edge lengths. Hence every rival has the same end bags, and we may orient the two trees to match them. Assume $`n\ge1`$, since otherwise these data suffice.

For an end bag with lengths $`A,B`$ put

```math
 F_{A,B}=1-x^A-x^B+b x^{A+B},\qquad
 h_{A,B}=(x^A+x^B-1)x^{-A-B}.
```

For an interior twig of length $`d`$ put $`f_d=1-bx^d`$ and $`g_d=1-x^d`$. Let the left end have lengths $`A,B`$, let $`d_i`$ be the twig length at vertex $`i+1`$, and write $`s_i`$ for the sum of the first $`i`$ trunk edge lengths. Define

```math
 L_0=1,\qquad
 L_i=\frac{x^{-s_i}g_{d_i}}{F_{A,B}\prod_{j=1}^i f_{d_j}}
 \quad(1\le i\le n).
```

Use the same construction from the right to obtain $`R_i`$. For $`0\le k\le n`$, $`E`$ supplies

```math
 \sum_{i=0}^k L_i R_{k-i}
 =(-1)^k\frac{[a^1 c^k]E}{[a^1 c^0]E}. \qquad (1)
```

Indeed a connected nonempty selected edge set hitting exactly $`r-k\ge2`$ branch vertices meets an interval. If we omit $`i`$ on the left we lose the first $`i`$ trunk edges and the factors for the first $`i`$ vertices, and replace $`f_{d_i}`$ by $`g_{d_i}`$ on the new left boundary when $`i>0`$. Its missing trunk edge prevents it from having three selected edges. The right boundary behaves independently, proving (1).

## What one end can hide

Only the left end contributes a pole at $`b=h_{A,B}`$ if the bags are different. Indeed no $`f_d`$ vanishes there and the end roots are distinct for distinct bags. At a first change of the left list its new data $`(s_i,d_i)`$ have to be distinguished by

```math
 x^{-s_i} W_{d_i},\qquad W_j=\frac{1-x^j}{1-h_{A,B}x^j}.
```

**Lemma.** If $`j\lt k`$ and $`W_j/W_k`$ is a monomial $`x^e`$ with integral exponent, then $`\{j,k\}=\{A,B\}`$ and $`e=k-j`$.

To see this, cross-multiply and substitute a primitive $`k`$-th root of unity. Since it is not a $`j`$-th root, $`h_{A,B}=1`$ there. By $`1-h_{A,B}=(1-x^{-A})(1-x^{-B})`$ this gives $`k\mid A`$ or $`k\mid B`$. In particular $`k\lt A+B`$. The orders at zero of $`W_j,W_k`$ are therefore $`A+B-j,A+B-k`$, respectively, so $`e=k-j`$. After substituting this value and canceling $`x^k-x^j`$, the identity reads

```math
 1-x^A-x^B=x^{A+B-j-k}(1-x^j-x^k).
```

Comparing the smallest exponents and then the remaining terms proves the lemma. Conversely $`W_A=x^B`$ and $`W_B=x^A`$.

In particular if the two versions of $`L_i`$ first differ in their data at $`i`$, but their difference has no pole at $`h_{A,B}`$, the end lengths are distinct and the two candidates for $`d_i`$ are $`A,B`$. In the order $`A`$ then $`B`$, writing the corresponding prefix lengths as $`s,s'`$, we have $`s-s'=B-A`$. Direct subtraction then gives

```math
 L_i-L'_i=
 \frac{x^{-s-A}(x^A-x^B)}{f_A f_B\prod_{j\lt i}f_{d_j}}. \qquad (2)
```

## Different end bags

Suppose the trees differ. There must be a first index $`i\le n`$ at which the data from one end differ, since the last trunk length follows from the total. By (1),

```math
 L_i-L'_i=-(R_i-R'_i).
```

If either side were zero, the data on that side would coincide, by the pole at $`b=x^{-d_i}`$ of $`g_{d_i}/f_{d_i}`$ and then the power $`x^{-s_i}`$. Thus both sides are nonzero. Neither can have a pole from an end bag since the other has no such pole. The lemma implies that **both** end bags have distinct lengths, and all four end lengths must occur among the interior lengths. Moreover putting $`b=0`$ in (2) on each side shows that the gaps coincide, since the difference of the two exponents in a Laurent binomial is unchanged by a sign or a monomial multiple. This contradicts the hypotheses.

## Identical end bags

Under the hypotheses, either the common bag consists of two equal lengths or one of its lengths does not occur in the interior. Write $`F=F_{A,B}`$ and $`h=h_{A,B}`$. Whenever the first difference between two lists is at $`i`$, the lemma says that their corresponding $`F L_i`$ values at $`h`$ differ. This applies to a list and its reversal as well.

Put $`U_i=F L_i`$, $`V_i=F R_i`$ for $`i>0`$ and $`S_i=U_i+V_i`$. These functions are regular at $`h`$. Writing $`\Delta`$ for the difference between the two trees, (1) becomes

```math
 F\Delta S_k=-\sum_{j=1}^{k-1}\Delta(U_j V_{k-j})
 \quad (1\le k\le n). \qquad (3)
```

Consider the two lists in one tree, reading inwards through $`m=\lceil n/2\rceil`$ positions from each end. This suffices to assign every twig and trunk length, using the total for any one remaining central trunk edge. As long as the two lists agree at earlier positions and those positions have been matched in the rival, (3) gives $`\Delta S_i=0`$ at the next position. After canceling the common earlier denominators, this identifies the two next data pairs up to interchange. Indeed the sum consists of two terms $`x^{-s}g_d/f_d`$. Different $`d`$ give distinct poles, and if the $`d`$ agree, the sum of two Laurent monomials identifies the two exponents with multiplicity.

Thus if the ends first differ at a position $`e\le m`$, we may align the lists of the rival through $`e`$ by choosing its orientation. If they never differ, reconstruction is complete. Suppose after alignment there is a first unmatched position $`f>e`$ through $`m`$. We have $`e+f\le n`$. For each $`k\lt e+f`$ we have $`\Delta S_k=0`$. This follows by induction in (3). Terms with both indices below $`f`$ agree, and an index at least $`f`$ pairs with an index $`j\lt e`$, where $`U_j=V_j`$ agrees in both trees. The two orders of that pair combine into $`U_j\Delta S_{k-j}=0`$.

At $`k=e+f`$ the only further pair is $`e,f`$, so (3) gives

```math
 F\Delta S_{e+f}=-(V_e-U_e)\Delta U_f.
```

Here $`\Delta S_f=0`$ implies that both lists change at $`f`$. At $`b=h`$ the left side is zero and both factors on the right are nonzero by the lemma, a contradiction. This completes the proof.

The theorem is partial progress on [Stanley's question](https://github.com/1337isnot1337/solved-conjectures/issues/315). The gap test does not decide the case of two common positive gaps with every end length available in the interior.
