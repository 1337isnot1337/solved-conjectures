# When forbidding a pair must destroy augmentation

**Reduction for [Xie and Xu, journal Conjecture 17](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p9/pdf#page=18), December 12, 2026.** I prove a structural condition on an extremal weighted counterexample. The conclusion uses only failures of ordinary augmentation near the top rank. It also restricts the two-link boundary case. The full conjecture in [issue 206](https://github.com/1337isnot1337/solved-conjectures/issues/206) remains open.

## Statement

In a downset of subsets of an $n$-element ground set let
$`E(S)=\{x\notin S:S+x\text{ is feasible}\}`$.
The additive 2-matroid axiom requires $`E(S)\cap T\ne\varnothing`$ for feasible sets with $`|T|\ge |S|+2`$. Give each point a positive weight. Write $I_j$ for the sum of products of weights over the feasible $j$-sets.

Suppose the weighted inequality
```math
 R=\frac{I_{k-1}I_{k+1}}{I_k^2}
 \le \frac{k(n-k)}{(k+1)(n-k+1)}
```
fails. Take the least possible $n$, an index $k$ with a failure there, and a system with **largest supremum** of $R$ over weights among all such systems at $n,k$. There are finitely many systems and [the supremum is finite](../marginals.md). Truncate to rank $k+1$, which preserves the axiom and all three levels.

Every such system has a partition into two nonempty classes $P,N$ with the following property. For **every** pair across the partition, except for a possible single forbidden pair, there are feasible sets $S,U$ satisfying
```math
 |U|=|S|+1,\qquad E(S)\cap U=\varnothing,
 \qquad |U|\in\{k-1,k\}.
 \tag{1}
```
One member of the pair belongs to $`S\setminus U`$, and the other member $j$ belongs to $E(U)$. We can require $U+j$ to be maximal. In particular, if all maximal sets have size $k+1$, then $|U|=k$ suffices.

Equivalently, form a graph by connecting $`S\setminus U`$ to $E(U)$ for every ordinary augmentation failure (1), and add the exceptional forbidden edge if present. Its complement must be disconnected. In the [two-marker case](../two-markers.md) there are further directed requirements on the links themselves, proved below.

## Why opposite changes of marginals matter

Use the three optimizing probability measures $`P_-,P_0,P_+`$ from [the earlier analysis](../two-markers.md). They are limits of the weighted laws at sizes $k-1,k,k+1$ along a sequence with ratios tending to the optimal $`R_*`$. For each point $i$, its three inclusion probabilities are
```math
 b_i-\delta_i,\qquad b_i,\qquad b_i+\delta_i,
 \qquad 0\lt b_i\lt 1,\qquad \delta_i\ne 0.
```
Set $`P=\{i:\delta_i\gt 0\}`$ and $`N=\{i:\delta_i\lt 0\}`$. Both are nonempty by [the strict marginal bounds](../marginals.md). For a pair $i,j$ across these classes, outside the exceptional pair, put
```math
 a=P_-(ij),\qquad b=P_0(ij),\qquad c=P_+(ij),
 \qquad \eta=a+c-2b.
```
Here $ij$ is the event that both occur. We have $`\eta\lt0`$. Indeed [the pair inequality (3)](../two-markers.md#an-extra-test-on-pairs) gives positive second difference for the event that the positive point occurs and the negative one does not. The single-point event has second difference zero.

Forbid every set containing both points and multiply the weights of $i,j$ by $s,t$ respectively. Under each of the original measures the multiplier is exactly
```math
 1+(s-1)\mathbf 1_i+(t-1)\mathbf 1_j+(1-s-t)\mathbf 1_{ij}.
```
Write $A,B,C$ for its three expectations. The new ratio along the optimizing sequence tends to $`R_*AC/B^2`$ whenever $B\gt0$. Directly,
```math
 \begin{aligned}
 A+C-2B &= (1-s-t)\eta,
 \\ (C-A)/2&=(s-1)\delta_i+(t-1)\delta_j
                  +(1-s-t)(c-a)/2 .
 \end{aligned}
```
On $s+t=1$ the second expression vanishes at
```math
 s=\frac{\delta_i}{\delta_i-\delta_j},\qquad
 t=\frac{-\delta_j}{\delta_i-\delta_j}.
```
Both numbers are positive. The line $A=C$ crosses $s+t=1$ there, since the slope of the second expression along $s+t=1$ is $`\delta_i-\delta_j\ne0`$. Move a small distance on $A=C$ into $s+t\gt1$, keeping both multipliers positive. Then $A=C\gt B\gt0$. Positivity of $B$ follows already from $b_i\lt1$. Thus the new ratio is strictly larger than $`R_*`$ at sufficiently late finite weights.

This contradicts the choice among **all** systems at the same order and index if the new downset still has 2-augmentation. The argument works also when the supremum was only approached at infinity.

## Lifting the obstruction to high rank

Failure after forbidding the pair means that some surviving sets $S,T$ with $|T|=|S|+2$ had only extensions destroyed by the prohibition. A larger gap can first be reduced by taking a subset of $T$. After possibly switching the names of the two points, we have
```math
 i\in S\setminus T,\qquad E(S)\cap T=\{j\}.
 \tag{2}
```
Indeed, the old axiom supplied some extension, and a new forbidden pair can kill only the extension by the partner of a point already in $S$. Conversely (2) gives failure directly since both $S$ and $T$ survive. Taking $U=T-j$ gives (1) apart from the size bound. In particular, for any such $S,U$, each extension of $U$ must also extend $S$, by the original axiom.

Whenever $T+z$ is feasible, apply the original axiom from $S$ towards $U+z$. No point of $U$ works. Thus $z$ extends $S$, in particular $z\notin S$. The feasible sets $S+z,T+z$ still satisfy (2). No old point of $U$ can become an extension by heredity, and the axiom forces $j$ to remain one. Iteration ends at a maximal larger set, whose size is at least $k$ by augmentation toward a set of size $k+1$. This proves (1) and the maximality assertion.

## A directed test for the exceptional links

Suppose the optimizing limit uses exactly one of the two markers $x,y$. Their marginal increments sum to zero. Label them so $x\in P$ and $y\in N$. Write $`\mathcal A,\mathcal B`$ for their respective links on the ordinary points. These are nonempty downsets **compatible in both directions**. From a set in either link toward a set two or more points larger in either link one can extend in the source link by a point of the target. This follows since the two markers are forbidden together. The highest rank of the two links is $k$, since the selected upper level has positive mass.

* For every ordinary $i\in P$ there are $`S\in\mathcal B`$ and $`T\in\mathcal A`$ with $|T|=|S|+2$ and $`E_{\mathcal B}(S)\cap T=\{i\}`$.
* For every ordinary $i\in N$ the same assertion holds with the links reversed.
* For every opposite-sign pair of ordinary points, (2) holds for a source in one link and a target in either link, with extensions taken in the source link.

In all three tests the target can be taken maximal in its link and to have size $k-1$ or $k$.

For the first assertion try deleting $i$ only from $`\mathcal B`$, meaning that all sets containing it are removed from that link. On the selected levels this forbids the mixed pair $y,i$. If the two links remain compatible, use the [two-marker construction](../two-markers.md#realizing-the-reduced-ratio-on-fewer-points) to realize them on the original number of points. Explicitly, take the new marked families and allow unmarked sets from the union of the links or obtained from a union member by adding one point. Compatibility gives 2-augmentation, as proved there. The marker weights tending to infinity give the reweighted limiting ratio from the preceding argument, a contradiction. Only an extension from the altered link toward the unaltered one could have failed. This is exactly the asserted directed witness. Exchanging the marker roles proves the second assertion. For the third, forbid the pair in both links and repeat the argument. The proof of lifting (2) uses only compatibility and heredity, so applies to both links, even if the target's own link has smaller rank.

There is also a quantitative test. With $`\ell=n-k`$, each marker satisfies
```math
 |\delta_x|=|\delta_y|
 \gt \max(b_x,b_y)
 \sqrt{\frac{1}{k^2}+\frac{1}{\ell^2}-\frac{1}{k^2\ell^2}}.
```
In fact the three selected totals involving either marker alone reduce to those of its link on $n-2$ points at middle index $k-1$. By minimality,
```math
 R_*(b_x^2-\delta_x^2)
 \le \frac{(k-1)(\ell-1)}{k\ell} b_x^2 .
```
Divide by $`R_*`$, use the strict violation and repeat for $y$.

## A joint second-order constraint

The same optimum gives unit vectors $v_i$ with
```math
 \sum_i\delta_i v_i=0,\qquad
 P_-(ij)+P_+(ij)-2P_0(ij)
     =2\delta_i\delta_j(1-\langle v_i,v_j\rangle).
```
For this statement include the diagonal with $ii$ meaning membership of $i$. Let $M$ be the matrix on the left. The Hessian of the log ratio in log weights is the sum of the two outer covariance matrices minus twice the middle covariance matrix. By the marginal identities it is $`M-2\delta\delta^{\mathsf T}`$. This is negative semidefinite, since every fixed log-weight perturbation of the limiting distributions is realized as a limit along the original sequence and cannot improve the optimum. Its row sums vanish because the three sizes are fixed. Thus $`\delta\delta^{\mathsf T}-M/2`$ is a Gram matrix with diagonal $`\delta_i^2`$ and row sums zero. Dividing each Gram vector by the corresponding nonzero $`\delta_i`$ gives the claim. This imposes simultaneous constraints on the pairs in addition to their individual signs.

## Checks and scope

[Finite check](check.py), run with Python 3 from this directory using `python3 -B check.py`. It reuses the [small-downset enumeration](../marker_check.py) and compares direct tests after a deletion against witnesses with **maximal** targets. On five points 2,860 of 67,150 pair prohibitions broke augmentation. On four ordinary points, 11,388 of 166,330 tests on ordered compatible pairs broke compatibility. Those tests include deleting one ordinary point in the first link and prohibiting a pair in both. The witness and direct tests agreed in every case.

The argument adds necessary conditions to the [marginal](../marginals.md) and [two-marker](../two-markers.md) reductions. It does not exclude the configurations satisfying the tests. Optimizing may change both the downset and the weights, so these restrictions need not hold for every unweighted failure if one exists. The [source and search record](https://github.com/1337isnot1337/solved-conjectures/issues/206#issuecomment-7655729253) distinguishes the graph problem, earlier low-rank results and failures at gap three. Author checks only. No independent review or Lean proof.

**Follow-up.** A [family of strict local maxima](stationary.md) passes these tests even with every pair on the top level. Another choice of weights gives a strictly larger ratio in the same family.
