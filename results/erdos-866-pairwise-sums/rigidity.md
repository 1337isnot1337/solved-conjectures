# Rigidity of the even residue class at seven

This strengthens the [seven-summand reduction](README.md) for the integer threshold $g_7$. In [Koch’s Theorem 2](https://doi.org/10.5281/zenodo.24543678) the upper bound has a factor two on the compressed extremum. Let $F_5$ have the integer convention too. We prove

```math
 g_7(N)=F_5(\lceil N/2\rceil)+O(1).
```

In fact, for sufficiently large $N$, **every** largest set avoiding seven summands has all its even elements in one residue class modulo four and misses only a bounded number of odd elements. The constant for the missing odds is absolute. The residue conclusion is stable. For every fixed $0\lt\theta\lt 1/48$ and all sufficiently large $N$, it holds for any avoiding set with at least
```math
 N+F_5(\lceil N/2\rceil)-N^\theta
```
members. In particular it holds within $N^\theta$ of maximum size. We do not assert this for $h_7$.

The idea is that a single even element in the other class forces the main class into a short initial or final interval, apart from a sparse tail. The compressed main class can then be enlarged by more elements than we lost. This contradicts optimality even when the original offending element was at an endpoint.

## 1. A quartet that can avoid prescribed values

Take an avoiding $A$ with the displayed size lower bound and keep $E,M,m,E^\circ$ from the [first proof](README.md). Write $r=|E|$ and $n=\lceil N/2\rceil$. The first proof and the known lower bound for $g_7$ give $F_5(n)\gg N^{2/3}$. Therefore $r\gg N^{2/3}$, so the second alternative of (2) in that proof applies. Its final compression estimate gives
```math
 m/2\le N^\theta+O((m+1)^{31/32})+O(\log N).
```
Thus $m=O(N^\theta)$ and all but $O(N^\theta)$ members of $E$ have a common parity $a$. Suppose there is a member $w$ of the opposite parity.

Choose a band $[p,q]$ with

```math
 100(q-p)\le\min(p,N+1-q),\qquad
 U_0=E_a\cap[p,q],\qquad |U_0|\gg r/\log N .
```

Such a band exists by subdividing the dyadic intervals from Section 3 of the first proof into a bounded number of equal or nearly equal pieces, using singletons for short intervals. In particular $p$ and $N+1-q$ are both $\gg r/\log N$.

For any prescribed $O(N^\theta)$ integers we can find a quartet as in that section avoiding all of them. Indeed some sum has $\gg |U_0|^2/N\gg N^{1/3}/(\log N)^2$ disjoint representing pairs in $U_0$. After choosing the first two pairs and their orientations, each of the four summands is affine with slope $1$ or $-1$ in the first entry of the third pair. Each forbidden integer thus costs at most four choices. All four summands have parity $a$ and lie in

```math
 [l,h]=[2p-q,2q-p].
```

In particular, choose any distinct $u,v\in E_a$ and form the triple

```math
 t_1=u+v-w,\quad t_2=w+u-v,\quad t_3=w+v-u.
```

These are distinct, have parity $1-a$, and sum in pairs to $2u,2v,2w$. If **every** $[l,h]+t_j$ lies in $[2,2N]$, we have a contradiction. Simply avoid the at most $3m$ integers in the union of the $M-t_j$ when choosing the quartet.

We can also reverse the coordinates by $e\mapsto N+1-e$ on $E$ and $b\mapsto N+1-b$ on summands. The sum interval $[2,2N]$ is invariant under the induced map $x\mapsto 2N+2-x$. For this reason we ignore the possible odd value 1 throughout this test. In the reversed coordinates use the reflected holes from $M\cap[2,2N]$. This test uses integer summands, since positivity of the triple need not survive reversal.

## 2. Concentration forced by one exception

We can orient the coordinates so that $w\ge 2p$. Otherwise $w\lt2p$ and $N+1-w\lt2(N+1-q)$, so $w>2q-N-1$. Pick distinct $u,v\in U_0$. For the first cross interval the extreme possible endpoints are bounded by $4p-q-w$ below and $4q-p-w$ above. They are in range by the two inequalities on $w$ and the band widths. For the other intervals use $|u-v|\le q-p$ and $1\le w\le N$. This contradicts Section 1.

In the chosen orientation retain the names for the band and the parity of the larger class. Put

```math
 T=\lfloor(w-l)/2\rfloor+1,\qquad t=N/w\ge1.
```

Two distinct members $u,v$ of $E_a$ above $T$ cannot be within $w/3$ of one another. Otherwise the first cross interval lies in $[2,2N]$ by $l+2(T+1)-w\ge2$ and $h\le 1.02p\le0.51w$. The others do too, since $2w/3\le t_2,t_3\le4w/3$. Thus at most $3t+1$ members of $E_a$ lie above $T$. At most one of these is in $U_0$.

Discard the two endpoint intervals defining $E^\circ$ in the current orientation, and compress the remaining members of $E_a$ up to $T$ as before. This gives

```math
 G=\{(e+a)/2:e\in E_a\cap E^\circ,\ e\le T\}\subseteq[1,D],
 \qquad D=\lceil T/2\rceil .
```

The same exclusion of five summands holds for $G$ in either orientation. In the reversed orientation one can simply reflect the five summands back before using the original extension by two. We have

```math
 |G|\ge r-3t-O(N^\theta),\qquad
 w/8\le D\le (w-l)/4+2,\qquad
 n-2D\ge l/2-4.
```

Also $G$ contains the compression $U$ of all but at most one point of $U_0$, so $|U|\gg r/\log N$ and $\max U-\min U\le(q-p)/2$. Since $w\ge2p\gg r/\log N$, we have $t=o(r)$, hence $|G|\gg N^{2/3}$. Applying the four-dimensional cube estimate to $G$ gives $D\gg N^{16/21}$. In particular $t^2=o(D)$, since $w\gg D$.

## 3. Enlarging a set of averages

Here is the elementary gluing argument. Suppose $G\subseteq[1,D]$ forbids five pairwise-average summands and $Y\subseteq[2D,n]$ is a Sidon set, meaning that all unordered sums, including doubles, are different. If $G\cup Y$ admits five summands $z_1\lt\cdots\lt z_5$, their first four must have all averages in $G$, with all four averages involving $z_5$ in $Y$.

Indeed, no four summands can have all averages in $Y$, by comparing the two pairings of their total. Hence $(z_2+z_3)/2\in G$. The first three have averages in $G$, and $z_3-z_1\le2(D-1)$. Each later summand has its three averages with these first three all in the same part, because the gap is at least $D$. If this part is $Y$ for both later summands, the four cross averages for indices $1,2$ against $4,5$ contradict Sidon. Hence all averages among the first four lie in $G$. Their diameter is at most $2(D-1)$ by subtracting their averages with a common third member. Thus the four averages involving $z_5$ likewise belong to just one part, which must be $Y$.

We use this observation in two ways.

* If every four points of $Y$ span at least $D$, the forbidden configuration is impossible.
* Suppose $Y=V+c$ for $V\subseteq G$, and $x+y-z\notin G$ whenever $x,y,z$ are distinct members of $V$. This condition already implies Sidon, since any nontrivial collision of two sums, including one with a double, would violate it. Translate $z_5$ to $z_5-2c$. This supplies a fifth summand for $G$ unless it equals an earlier $z_j$. In that case put $v_i=(z_i+z_j)/2\in V$ for $1\le i\le4$. For distinct $i,h$ different from $j$, we would have $v_i+v_h-v_j=(z_i+z_h)/2\in G$, again impossible.

## 4. Two sizes of the discarded tail

Fix $\theta\lt\beta\lt\gamma\lt 1/48$. If $t>N^\beta$, put $B=\lceil 2D/5\rceil$ and take

```math
 Y=\{2D+jB+j^2:0\le j\lt\lfloor 4t\rfloor\}.
```

Its largest element is at most $2D+(8/5)tD+O(t^2)\le n$ for large $N$, since $D\le w/4$ for large $N$ and $t^2=o(D)$. Every four span more than $D$. Equality of two pair sums first forces equality of the sums of indices, since the square terms contribute $O(t^2)=o(B)$. Equality of the sums of squares then gives the same unordered pair. The first gluing criterion applies.

If $t\le N^\beta$, choose $R=\lceil N^\gamma\rceil$ distinct elements of $U$ uniformly at random to form a sample. To count ordered triples $x,y,z\in U$ with $x+y-z\in G$, fix $y$ and apply (1) of the [first proof](README.md) to $S=G$, $X=U+y$, $Y=-U$. The set $G$ has no four-dimensional cube. The number of triples is at most

```math
 O\big(|G|^{1/2}|U|^{5/2-1/16}\big).
```

The expected number of offending triples of distinct elements in the sample is therefore

```math
 O\big(R^3 (|G|/|U|)^{1/2}|U|^{-1/16}\big)
 = O\big(R^3 N^{-1/24}(\log N)^{9/16}\big)=o(R).
```

Here $|G|/|U|\ll\log N$, $|U|\gg N^{2/3}/\log N$, and $2\gamma\lt1/24$. Choose a sample with $o(R)$ offending triples and delete one point of each to leave $V$ of size $(1-o(1))R$. Translate its minimum to $2D$. The band width and $n-2D\ge l/2-4$ ensure the translate fits. The second gluing criterion applies.

In the first case the gain over $r$ is at least $t-O(N^\theta)-1$, and in the second at least $(1-o(1))R-3N^\beta-O(N^\theta)$. Thus $|G\cup Y|>r+N^\theta$ for all sufficiently large $N$. But $r-m\ge F_5(n)-N^\theta$, contradicting this enlargement. The exceptional parity is impossible.

Finally, specialize to an extremal set. The end-interval estimate gives $r-m\le F_5(n)+O((m+1)^{31/32})-m$. Comparing with $r-m=g_7(N)-1\ge F_5(n)$ forces $m=O(1)$ and proves the claimed transfer.
