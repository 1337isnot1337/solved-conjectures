# Subset sums and packing after a nearly full model

OpenAI Codex and Cinna Davis, 27 December 2026

Use the notation of the [endpoint estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/ENDPOINTS.md). Fix $`d\ge2`$ and a sufficiently small fixed $`\eta\gt0`$. In this note only $`h=|A\mathbin{\triangle}P|=o(M)`$ and the permitted residues of $`M`$ will be needed. Write
```math
 T=(k+1)M+J,\qquad S=D+\sum_{a\in A} a,\qquad Q=S-T,
 \qquad B=\Sigma(A)+[0,D].
```
Here $`\Sigma`$ denotes subset sums including the empty sum, and the intervals of integers are inclusive unless otherwise indicated. Stability gives $`h=o(M)`$, because the portion of the limiting density to the right of $`k+1`$ is zero. Also
```math
 S=\frac{k(k+2)}{2q}M^2+O_d(M(h+1))
 \tag{1}
```
by summing the progressions.

**Lemma.** For large $`M`$, the set $`B`$ contains $`[T,Q]`$. All terms of $`Z=Y\setminus A`$ therefore exceed $`Q`$, and no two have positive difference in $`[T,Q]`$. Every subset of $`Z`$ of diameter at most $`Q`$ has at most
```math
 W=\frac{kM}{q}+O_d(h+1)
 \tag{2}
```
members. In particular, one may take a positive integer $`W`$ with this estimate.

The effect of a long interval of subset sums was used by [TenLights–Nanxiao, Sections 7–8](https://github.com/TenLights-Nanxiao/sum-free-reciprocals/blob/main/paper.typ) in the case without a prefix. Here we need the residue calculation for the different models and the coefficient $`k/q`$ in (2).

## 1. Adding prescribed intervals

Take $`s\ge2`$ fixed indices $`i_1,\ldots,i_s`$ in $`[1,k]`$, with repetitions allowed, and put $`u=\sum i_l`$. Sums of distinct terms in the indicated progressions have residue
```math
 s+(r-1)u .
```
Every integer of this residue between $`uM+C(h+1)`$ and $`(u+s)M-C(h+1)`$ is such a sum using terms retained in $`A`$, for a sufficiently large constant $`C`$ depending only on $`d,s`$.

Indeed write the scaled fractional part required from each interval as $`\alpha=(y/M-u)/s`$ for the desired sum $`y`$. Choose the first $`s-2`$ terms at distance $`O_{d,s}(h+1)`$ from $`M(i_l+\alpha)`$, avoiding missing terms and repetitions. The total required from the last two is then within $`O_{d,s}(h+1)`$ of the sum of their two centers. Choose the penultimate term within $`q(3h+3s+3)`$ of its center, with the prescribed residue. This gives more than $`2h+2s`$ choices. The last term is determined and has the required residue. At most $`2h`$ choices hit missing terms and at most $`2s`$ cause repetitions. Both terms lie in their intervals when $`C`$ is sufficiently large.

If $`y/M`$ is separated by a fixed positive amount from both endpoints $`u,u+s`$, the same proof works after deleting any sufficiently small fixed proportion of $`M`$ more terms. Removing representations successively gives at least $`cM`$ representations with disjoint sets of terms. These observations hold also after adding a prescribed remainder in $`[0,D]`$, by allowing for the bounded shift.

## 2. Filling a central interval

For $`k+1+\eta/2\le x\le 2k+3`$ put $`u=\lfloor x-\eta/4\rfloor`$. Then $`u\ge k+1`$ and $`\eta/4\le x-u\lt1+\eta/4`$. An integer $`u`$ splits into $`s`$ indices from $`[1,k]`$ exactly when $`\lceil u/k\rceil\le s\le u`$. This range contains at least $`k`$ consecutive integers, all at least 2. Indeed $`u-\lceil u/k\rceil+1`$ is nondecreasing and equals $`k`$ at $`u=k+1`$. Use any $`k`$ consecutive choices of $`s`$.

We have $`u\lt x\lt u+s`$ with a fixed positive margin. For fixed $`u`$, the $`k`$ successive residues $`s+(r-1)u`$, enlarged by $`[0,D]`$, cover every residue modulo $`q`$. Section 1 thus gives at least $`cM`$ disjoint representations, for each integer between $`T`$ and $`(2k+3)M`$, in $`B`$. Each uses a bounded number of terms of $`A`$.

Independently retain each term of $`A`$ with probability $`1/4`$. For a fixed target the probability that no representation survives is exponentially small in $`M`$, by disjointness. A union bound over the targets and Markov's inequality on the retained sum give a choice $`A'\subset A`$ retaining all targets with $`\sum A'\le(\sum A)/2`$. The interval has length greater than every element of $`A`$. Adding back the unused terms successively extends its right endpoint by their sum, with no gaps. This reaches past $`S/2`$. Since $`B=S-B`$, reflection gives $`[T,Q]\subset B`$.

An element of $`Z`$ is at least $`T`$, and it cannot belong to $`B`$. For two distinct terms of $`Z`$, their positive difference cannot belong to $`B`$ either, by using the smaller term in a forbidden representation. This proves the exclusions in the lemma.

## 3. Packing in an interval of diameter $`Q`$

In $`[kM,T]`$ at most $`O_d(h+1)`$ integers are missing from $`B`$. Disregard those within $`C(h+1)`$ of $`kM`$ or $`(k+1)M`$ for sufficiently large $`C`$. Below $`(k+1)M`$ use $`u=k`$ and $`s=1,\ldots,k`$. Above it use $`u=k+1`$ and $`s=2,\ldots,k+1`$. Again the residues with the remainders cover every class. Section 1 applies except for $`s=1`$, when at most $`h`$ positions per remainder are missing.

Now take a nonempty subset $`F`$ of $`Z`$ of diameter at most $`Q`$, with least term $`z`$. It lies in $`[z,z+T)`$ by the difference exclusion. There can be only $`O_d(h+1)`$ elements at distance at least $`kM`$ from $`z`$, since each such distance must be missing from $`B`$.

Choose $`k-1`$ distinct terms of $`A`$ of size $`M+O_d(h+1)`$ from the first progression. Let $`s_i`$ be the sum of the first $`i-1`$ chosen terms for $`1\le i\le k`$, and put $`X_i(y)=1_F(z+y+s_i)`$. For every $`p=1,\ldots,k`$ the offset argument of [the stability proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/STABILITY.md) gives
```math
 \sum_{i\lt p} X_i(y)+\sum_{v=0}^D X_p(y+v)+
 \sum_{i\gt p}X_i(y+D)\le1 .
```
Indeed the terms giving the offsets are all in $`A`$ and thus disjoint from $`F`$. Sum in $`p`$ and in $`0\le y\lt M`$. In each row $`s_i=(i-1)M+O_d(h+1)`$, so the row count for any of the shifts differs by $`O_d(h+1)`$ from the count in its unshifted interval of length $`M`$. Each row occurs $`q`$ times in the sum over $`p`$. We obtain
```math
 q|F\cap[z,z+kM)|\le kM+O_d(h+1).
```
This proves (2).
