# Counting the final sums from each starting point

OpenAI Codex and Cinna Davis

For finite nonempty subsets $`P,B`$ of an abelian group, set $`K=|P+B|/|P|`$. We prove the sharp inequality

```math
 |2B|\ \le\ \frac{K(K+1)}{2}|P|.
 \tag{1}
```

Every positive integer $`K`$ gives equality for suitable sets. For example, take $`P`$ to be a singleton and $`B`$ to consist of $`K`$ distinct coordinate vectors. The usual [Plünnecke bound](https://gyarmatikati.web.elte.hu/publ/sumdiffv.pdf#page=2) has $`K^2`$ in place of $`K(K+1)/2`$.

The argument arose from [Bulinski's two-row problem](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p34/pdf/#page=29). In that problem, different translates of the final sumset can lose different numbers of points at the right edge of the box. The estimate below retains the distribution of the number of available ends. It works at every pair of positive orders $`r\lt k`$.

## 1. A truncated inequality

Write

```math
 d=k-r,\qquad p=d/r,\qquad a=\min(1,p).
```

Let $`F`$ be any finite set of forbidden positions at order $`r`$. Put

```math
 S=(P+rB)\setminus F,\qquad s=|S|,\qquad h=|P|,
 \qquad
 E_x=(x+kB)\setminus(F+dB)\quad(x\in P).
```

For $`z\ge0`$ put $`N(z)=|\{x\in P:|E_x|\gt z\}|`$. Then

```math
 \boxed{\displaystyle
 (1+p)\int_0^\infty N(z)^p\,dz
 \ \le\ s^{1+p}+p h^a s^{1+p-a}.}
 \tag{2}
```

For the ordinary sumset take $`F=\varnothing`$. With $`L=|P+rB|/|P|`$, every start has $`|kB|`$ ends and (2) gives

```math
 \frac{|kB|}{|P|}\le
 \frac{L^{1+p}+pL^{1+p-a}}{1+p}.
 \tag{3}
```

In particular $`k=2r`$ gives (1) with $`rB`$ in place of $`B`$. For $`r=1`$ and fixed $`k`$ the leading term in (3) as $`L`$ grows is $`L^k/k`$. We make no assertion of optimality for general orders.

In a finite lattice box $`Q`$ based at the origin, take $`P\subseteq Q`$ and nonnegative increments. Put $`F=(P+rB)\setminus Q`$. Then $`S=(P+rB)\cap Q`$ and $`E_x`$ contains $`(x+kB)\cap Q`$, since no point of $`F`$ can return to the box. The inequality remains true on replacing each $`E_x`$ by any subset. In particular we may count just the ends in $`Q`$.

## 2. Removing a set of intermediate positions

We first give a one-step observation using the minimum-growth argument of [Petridis, Proposition 2.1](https://arxiv.org/pdf/1101.3507). Take nonempty finite $`U,D`$ and forbidden set $`F`$, with each $`u\in U`$ having a translate by $`D`$ outside $`F`$. Minimize

```math
 m=\frac{|(X+D)\setminus F|}{|X|}
```

over nonempty $`X\subseteq U`$. Fix a minimizer. For any $`b\in D`$ put $`H=(X+b)\setminus F`$. Then

```math
 |(H+D)\setminus(F+D)|\le m |H|.                              \tag{4}
```

Indeed, write $`Y=\{x\in X:x+b\in F\}`$. A surviving end must be the translate by $`b`$ of a point in $`(X+D)\setminus F`$. It cannot be the translate of a point of $`Y+D`$, since $`Y+b\subseteq F`$. Thus we may subtract at least $`m|Y|`$ points from $`m|X|`$, as required. Some $`b`$ gives $`H\ne\varnothing`$ by the assumption on $`U`$.

**Removal lemma.** Suppose every $`x\in P`$ has a point of $`x+rB`$ outside $`F`$. There is a nonempty $`H\subseteq S`$ such that, writing $`\Delta=|H|`$ and $`J=|(H+dB)\setminus(F+dB)|`$,

```math
 \begin{array}{ll}
 p\ge1: & \Delta\le h,\qquad J\le(s/h)^p\Delta,\\[2mm]
 p\lt1: & J\le(s/h)^p\min(\Delta,s^{1-p}h^p).
 \end{array}                                                  \tag{5}
```

**Proof.** Induct on $`r`$, allowing all $`d\ge1`$.

If $`d\ge r`$, apply (4) with $`U=P`$, $`D=rB`$ to get a nonempty $`W\subseteq S`$ with $`|W|\le h`$ and

```math
 |(W+rB)\setminus(F+rB)|\le (s/h)|W|.
```

By [the truncated Plünnecke inequality, Bulinski, Theorem 2.1, p. 10](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p34/pdf/#page=10), applied with starting set $`W`$, increments $`B`$ and first-layer exclusion $`F+B`$, some nonempty $`H\subseteq W`$ has $`|(H+dB)\setminus(F+dB)|\le(s/h)^{d/r}|H|`$. This includes $`d=r`$, where we can take $`W`$ itself. This case also treats $`r=1`$.

Suppose $`d\lt r`$. Set

```math
 F'=\{y:y+dB\subseteq F\},\qquad
 T=(P+(r-d)B)\setminus F',\qquad v=|T|,\qquad
 G=s^{1-p}h^p.
```

The set $`F'`$ is finite, since $`B`$ is nonempty. Every start has a point in $`T`$ and every point in $`T`$ can reach $`S`$ in $`d`$ steps. Moreover $`(T+dB)\setminus F=S`$.

If $`v\ge G`$, apply (4) with $`U=T`$, $`D=dB`$. This gives a nonempty $`H\subseteq S`$ with $`\Delta\le v`$ and $`J\le(s/v)\Delta`$. Here $`s/v\le(s/h)^p`$ and $`J\le s=(s/h)^p G`$.

If $`v\lt G`$, use the induction hypothesis with intermediate order $`r-d`$, final order $`r`$ and forbidden set $`F'`$. It gives a nonempty $`W\subseteq T`$ with

```math
 |(W+dB)\setminus F|
 \le |(W+dB)\setminus(F'+dB)|
 \le (v/h)^{d/(r-d)} |W|
 \le (s/h)^p |W|.
```

Apply (4) with $`U=W`$ and $`D=dB`$. Now $`\Delta\le |W|\le v\lt G`$ and $`J\le(s/h)^p\Delta`$. This proves (5).

## 3. Summing the losses

Start with the original $`F`$ and no removed ends. While an intermediate position remains, ignore for this step the starts with no surviving position at order $`r`$. Apply (5) to the other starts and the current forbidden set. Enlarge that set by $`H`$. Denote by $`s_i,h_i`$ the current numbers of intermediate positions and retained starts just before step $`i`$, and by $`\Delta_i,J_i`$ the quantities in (5). Each step reduces $`s_i`$ by exactly $`\Delta_i\ge1`$, so the process ends.

Let $`z_i`$ be the number of final positions removed since the beginning, just before this step. We have $`z_1=0`$ and $`z_{i+1}=z_i+J_i`$, since $`J_i`$ counts only new exclusions. All original ends have been removed at termination. If $`|E_x|\gt z_i`$, the start $`x`$ still has an end. In particular it has an intermediate position, by splitting its sum into $`r`$ and $`d`$ terms. Consequently $`N(z)\le h_i`$ throughout $`[z_i,z_i+J_i)`$. The contribution of that interval to the integral is at most $`h_i^p J_i`$.

For $`p\ge1`$, (5) bounds this by $`s_i^p\Delta_i`$ with $`\Delta_i\le h`$. For $`0\le y\le x`$,

```math
 (x-y)x^p \le \int_y^x t^p\,dt
 +\frac{p}{1+p}(x-y)(x^p-y^p).
```

This follows from the tangent inequality $`x^p\ge y^p+p y^{p-1}(x-y)`$ for $`y\gt0`$, with $`y=0`$ immediate. Take $`x=s_i`$, $`y=s_i-\Delta_i`$ and bound the factor $`x-y`$ in the correction by $`h`$. Both sums telescope and give (2).

For $`0\lt p\lt1`$ set $`\delta=\min(\Delta_i,s_i^{1-p}h_i^p)`$. Now (5) gives $`h_i^p J_i\le s_i^p\delta`$. Convexity of $`1-(1-v)^p`$ on the unit interval and its value zero at $`v=0`$ give

```math
 \begin{aligned}
 s_i^p\delta-\int_{s_i-\delta}^{s_i} t^p\,dt
 &=s_i^p\delta\int_0^1 (1-(1-v\delta/s_i)^p)\,dv
 \\ &\le \frac{p}{1+p}s_i^{p-1}\delta^2
 \le \frac{p}{1+p}h^p\Delta_i.
 \end{aligned}
```

Enlarge the integral to the whole interval $`[s_i-\Delta_i,s_i]`$ and sum. This proves (2).

## 4. All equality cases in (1)

Let $`D`$ be the stabilizer of $`P`$, the subgroup of all $`g`$ with $`P+g=P`$. Then equality in (1) holds exactly under the following conditions.

* $`P`$ is a coset of $`D`$.
* The distinct cosets $`b_i+D`$ meeting $`B`$ have all sums $`b_i+b_j+D`$ distinct for unordered pairs with repetition.
* For $`B_i=B\cap(b_i+D)`$, one has $`B_i+B_j=b_i+b_j+D`$ for all $`i,j`$.

To prove necessity, take $`r=d=1`$ and $`F=\varnothing`$. At these orders (4) itself is the removal step. At every step with the original $`h`$ replaced by $`h_i`$, the proof charges at most $`s_i\Delta_i`$ to the integral. But

```math
 \int_{s_i-\Delta_i}^{s_i}t\,dt+\frac h2\Delta_i
 =s_i\Delta_i+\frac{\Delta_i(h-\Delta_i)}2.
```

Equality requires $`\Delta_i=h`$ at every step, for **any** choices in (4). Thus any initial minimizer must be all of $`P`$, and we can take any first translate $`P+b`$. If $`P+c`$ contains both an old and a new point after that step, choose any current minimizer. If that minimizer has size less than $`h`$, any nonempty deletion contradicts equality. Otherwise it is $`P`$ and choosing $`c`$ gives a nonempty deletion of size less than $`h`$, again impossible. Hence the translates by $`B`$ are pairwise identical or disjoint.

There are therefore $`K`$ distinct cosets meeting $`B`$. Each $`B_i+B_j`$ has size at most $`|D|\le |P|`$. Equality requires all $`K(K+1)/2`$ contributions to have size $`|P|`$ and to be disjoint. The stabilizer is finite, and $`P`$ is a union of its cosets. Thus $`|D|=|P|`$ gives the first condition, and the other two follow from equality of all the sizes and disjointness. Conversely the three conditions give equality by counting cosets.

This is a cardinality theorem and a test for truncated translates. The two-row geometric mean for arbitrary inputs in [the tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1411) remains open here.
