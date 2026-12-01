# Interpolating the minimum block size across a whole interval

Write $Q(t)=t^2+t+1$ and let $e(v)$ be the nonnegative part of the difference between $\sqrt v$ and the best achievable minimum block size. Put
```math
E_t=\max_{Q(t)\lt v\le Q(t+1)}e(v),\qquad
s_t=\min_{\sqrt t/2\le u\le\sqrt t} e(Q(t)+u),
```
with integer arguments. For all sufficiently large $t$ for which $s_t\le t^{1/16}$,
```math
s_t\le E_t\lt s_t+3.
```

Thus one witness anywhere in the indicated band controls the worst deficit at all $2t+2$ sizes in the interval. The construction restores points to an embedded design and occasionally deletes a small set. It avoids multiplying the starting deficit, even when that deficit grows. The same upper bound holds with any fixed choice of $u$ in the band in place of the minimum, if its deficit satisfies the stated threshold.

## Restoring the exceptional lines

Let $S$ be a subset of a plane of order $q$, of size $n$. Call a line exceptional if it contains at most one point of $S$. List all $h$ such lines as $L_1,\ldots,L_h$. Suppose every other line meets $S$ in at least $b$ points. Let $R$ be the holes on none of the exceptional lines, and put $D=|R|$.

At stage $j$, start with $S$ and restore every hole on an exceptional line except for those that lie on one of $L_{j+1},\ldots,L_h$. Denote this baseline by $S_j$ and its size by $a_j$. At each stage one can add any subset of $R$, so all sizes in $[a_j,a_j+D]$ are attained. We have $a_0=n$ and $a_h+D=Q(q)$. The difference $a_j-a_{j-1}$ is at most $q+1$, since every point that first becomes available at stage $j$ lies on $L_j$.

Originally ordinary lines still contain their original points. Unreleased lines contain exactly their original points, even after the arbitrary additions from $R$. Every released line contains all its points except possibly its meets with the remaining exceptional lines. Thus, at every stage, each line has at most one point or at least $\min(b,q+2-h)$ points. This includes former exceptional lines originally containing one retained point where two or more exceptional lines meet.

The gaps between successive attained intervals can be filled by deleting at most $\max(0,q-D)$ points from the *next* baseline. The smallest integer above the preceding interval is $a_{j-1}+D+1$, at most $q-D$ short of $a_j$ when it is below $a_j$. The same method covers sizes below $n$ by starting at $S_0$.

## Applying the embedding theorem

Choose a minimizing $u$, write $n=Q(t)+u$, $s=s_t$, $c=\lceil s\rceil$, and take a design attaining $e(n)$. Its blocks have size at least $\sqrt n-s$ and at least $t+1-c$. Shrikhande and Singhi embed it in a plane of order $q=\lfloor\sqrt n\rfloor+g-1$ with $|g|\le c+2$, once $n$ exceeds a fixed polynomial in $c$. They state that its degree can be taken at most 30. Here $\lfloor\sqrt n\rfloor=t$, so $q=t+i$ with $1\le i\le c+1$. The growth condition suffices since $30/16<2$. The plane has to hold more than $Q(t)$ points, which gives the lower bound on $i$. [Shrikhande and Singhi, Theorem 1.1 and the following paragraph](https://www.academia.edu/28761914/On_a_problem_of_Erd%C5%91s_and_Larson)

The plane has $2iq+i-i^2-u$ holes. By the [exceptional-line union bound](README.md#recovering-the-point-set), $h\le2i-1$ because $u>i^2$ for large $t$. Removing these lines from the holes leaves
```math
D\ge q-u-i^2-i+1.
```

Every ordinary line traces a block of the witness. Every line restored at a later stage has at least $q+2-h\ge t-i+3\ge t-c+2$ points, which is at least $\sqrt n-s$. Consequently throughout every attained interval the minimum block size is at least $\sqrt n-s$.

To bridge the gaps and reach down to $Q(t)+1$, it suffices to delete at most $m=u+i^2+i$ points from any one baseline. Each baseline contains $S$ and has size at least $n=(1-o(1))q^2$. Inside it one can choose $m$ points with no three collinear. After choosing $j$ points at most $j+\binom{j}{2}(q+1)$ points are forbidden by the chosen points and their secants. Uniformly for $j<m$ this is at most $(1/2+o(1))q^2$, since $m\le(1+o(1))\sqrt q$. Deleting as many of these points as required costs at most two on each line. Previously exceptional lines still having at most one point remain harmless. Traces of size at least two form a design, and all are proper since the target size is greater than $q+1$.

Finally $Q(q)\ge Q(t+1)$ and $\sqrt{Q(t+1)}-\sqrt n<1$. The constructed design at each requested size has deficit less than $s+3$, as claimed.

## Longer intervals of simultaneous failure

Fix $0<\varepsilon<1$ and an integer $k\ge2$ with $1/k<\varepsilon$. Replace the sample band by $t^{1-\varepsilon}/2\le u\le t^{1-\varepsilon}$. With $s$ the minimum deficit there, assume $s$ is bounded, or more generally $1+s=t^{o(1)}$. Then the same argument gives $E_t<s+k+1$ for all sufficiently large $t$ in the sequence. Here $u>i^2$ still holds, and the deletion budget $m=u+i^2+i$ is $o(q^{1-1/k})$.

To see that each baseline admits such a deletion, sample each of its points independently with probability $2m/|S_j|$. The expected sample size is $2m$. The expected number of collinear sampled $(k+1)$-subsets is at most
```math
Q(q)\binom{q+1}{k+1}\left(2m/|S_j|\right)^{k+1}
=O_k(m^{k+1}/q^{k-1})=o(m).
```
Delete one point from each such subset that survives. Some outcome leaves at least $m$ points and meets each line at most $k$ times.

In particular, if the original conjecture is false, choose $t$ along which $E_t$ tends to infinity. The minimum deficit in each of these prescribed bands must then tend to infinity. Otherwise a bounded subsequence would produce a uniform bound for $E_t$ there. Thus failure would force simultaneous bad sizes throughout intervals of order $t^{1-\varepsilon}$ immediately above the scale $Q(t)$, for every fixed $\varepsilon>0$ below one. The interpolation argument gives no such bad interval unconditionally.
