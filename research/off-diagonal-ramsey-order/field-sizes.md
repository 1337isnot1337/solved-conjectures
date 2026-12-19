# Optimizing over all prime fields and all lengths

Use the ordered flag construction of [Bradač, Section 2.5](https://arxiv.org/abs/2605.28793v3). For a field $F$ the vertices are positions in a list of incident point–hyperplane pairs $(a_i,H_i)$ of $\mathrm{PG}(d,F)$, allowing repetitions. Join $i<j$ if $a_i\in H_j$ and $a_j\notin H_i$. Write $B_d(t)$ for the largest possible number of vertices in such a graph with independence number less than $t$, **optimizing over all prime fields**, all orders and all choices of flags.

**Theorem.** For every fixed $d\ge3$,

```math
 B_d(t)=\Theta_d\left(\frac{t^d}{(\log t\,\log\log t)^{d-1}}\right).
 \tag{1}
```

The [probabilistic construction](flag-streams.md) supplies the lower bound on $B_d$. The [backwards selection](flag-obstruction.md) bounds the length of any sufficiently long stream relative to the field. Here we show why choosing a much larger field cannot circumvent that restriction. This conclusion concerns the specified construction. The general constant-factor Ramsey problem is still open here.

## 1. Reduction to a plane

We claim that if an ordered flag graph in dimension $d\ge2$ has at least $t^{d-.0005}$ vertices and independence number less than $t$, then for large $t$ the following hold.

* In a field of size $q\le t^{7/4}$ we have $q\le C t/\log t$.
* Characteristic zero and characteristic $p\ge t^{7/4}$ are impossible.

These alternatives suffice for prime fields. They leave a gap for large extension fields of small characteristic.

Indeed, in any such graph on $h\ge2t$ vertices the average degree is at least $h/t-1$. This follows by ordering the vertices randomly and taking the ones preceding all their neighbors, giving expected independent set size at least $h/(1+\text{average degree})$. Some vertex $j$ therefore has at least $h/(4t)$ **earlier** neighbors. They all have points on $H_j$ and their hyperplanes are different from $H_j$, by the second edge condition. Replacing each of their hyperplanes by its intersection with $H_j$ gives an ordered flag graph one dimension lower, with every adjacency between the retained positions preserved. The list order here is always the original one.

Iterate $d-2$ times. We obtain at least $4^{2-d}t^{2-.0005}$ positions in a plane, so retain exactly $n=\lfloor t^{1.999}\rfloor$. This graph is triangle-free. In a triangle $i<j<k$ the points $a_i,a_j$ are distinct since $a_j\notin H_i$. The lines $H_j,H_k$ both contain them, so they coincide, contradicting $a_k\notin H_j$.

## 2. Multiplicities with no field size bound

Every point and every line occurs fewer than $t$ times, since its positions are independent. We may trim to multiplicity at most $t^{.01}$ while keeping $(1-o(1))n$ positions. To see this let $\mathcal L$ be the lines occurring more than $t^{.01}$ times, with $l=|\mathcal L|\le t^{1.989}$. Let $\mathcal X$ be the set of points on at least $t^{.998}$ of these lines, with $x=|\mathcal X|$. For the incidence count $I$ we have

```math
 xt^{.998}\le I\le l+x\sqrt l .
```

For the upper bound let $b_L$ count the points of $\mathcal X$ on $L$. Then $\sum_{L\in\mathcal L} b_L(b_L-1)\le x^2$ since a distinct pair of points determines its line. Apply Cauchy–Schwarz to the positive parts of $b_L-1$. In particular $x\le 2l/t^{.998}\le2t^{.991}$ for large $t$. The corresponding positions are $o(n)$.

As in [the finite-plane selection](flag-obstruction.md#2-removing-high-multiplicities), choose each line of $\mathcal L$ independently with probability $t^{-.998}$ and keep its positions at points on no other chosen line. This is an independent set, and outside $\mathcal X$ each position on a line of $\mathcal L$ is kept with probability at least $c t^{-.998}$. Since the independence number is less than $t$, the number of such positions is $O(t^{1.998})=o(n)$. Use duality for points of high multiplicity. The argument works without any bound on the ambient plane.

Let $m$ be the remaining length. We have $m\sim n$. For each point and line write $w_a$ and $v_L$ for the remaining multiplicities, respectively. Each family has total weight $m$ and maximum weight at most $t^{.01}$.

## 3. Too many incidences

The remaining graph is triangle-free with independence number less than $t$. We claim its edge count, hence also the weighted incidence count, satisfies

```math
 I_w=\sum_{a\in L}w_a v_L\ \ge\ c\,m^2\log t/t .
 \tag{2}
```

Indeed its average degree $D$ is at least $m/t-1$, so $\log D\gg\log t$. Discard the vertices of degree greater than $2D$. At least half remain. The [triangle-free estimate](flag-obstruction.md#sparse-selection) on the remaining graph gives $t\ge c m\log D/D$. Each edge contributes a distinct pair of incident positions to $I_w$. This proves (2).

If $q\le t^{7/4}$, the [projective plane identity](flag-obstruction.md#1-passing-to-a-plane) bounds the incidence matrix on vectors orthogonal to constants by $\sqrt q$. Hence

```math
 I_w\le \frac{m^2}{q}+\sqrt q\,\|w\|_2\|v\|_2
 \le \frac{m^2}{q}+t^{.885}m .
```

The error is $o(m^2/t)$, proving the first part of the claim.

Suppose instead that the characteristic is zero or $p\ge t^{7/4}$. In an affine chart, pad each of the two unweighted affine supports to exactly $m$ distinct points and $m$ distinct lines. There is room since the field is infinite or has at least $t^{7/4}$ elements. Apply [Stevens and de Zeeuw, Theorem 3](https://arxiv.org/pdf/1609.06284v4#page=2). The sizes are equal and in positive characteristic $m^{11}\le t^{22}=o(p^{15})$. Incidences on the line at infinity or with a point at infinity contribute at most $2m$ before weighting. Thus

```math
 I_w\le C t^{.02}\left(m^{22/15}+2m\right)
     =o(m^2/t),
```

since $1.02-(8/15)\cdot1.999<0$. This contradicts (2) and proves the claim.

## 4. Conclusion

Write $`G=t^d/(\log t\,\log\log t)^{d-1}`$. To prove the upper bound in (1), take a stream of length $N\ge G$ with independence number less than $t$ over any prime field. Then $N\ge t^{d-.0005}$ for large $t$, so the claim gives $q\le C t/\log t$. The bound from [a projective line](flag-obstruction.md#1-passing-to-a-plane) gives $N\le C_d t q^{d-1}$, forcing $q\to\infty$. Consequently

```math
 \frac{N}{q^d\sqrt{\log q}}\ \ge
 \ c_d\frac{\sqrt{\log t}}{(\log\log t)^{d-1}}\longrightarrow\infty .
```

Now the [backwards selection theorem](flag-obstruction.md) gives $`q\log q\,\log\log q\le C_d t`$. It follows that $`q=O_d(t/(\log t\,\log\log t))`$, by considering $q\le\sqrt t$ and $q>\sqrt t$ separately. Substitution in $N\le C_d t q^{d-1}$ proves (1).

**Dependency and scope.** The only extra incidence input is [Sophie Stevens and Frank de Zeeuw, An improved point-line incidence bound over arbitrary fields, arXiv:1609.06284v4](https://arxiv.org/abs/1609.06284v4), Theorem 3, with equal set sizes. The [source comparison](sources.md) records the dependencies of the construction. The upper bound on $B_d(t)$ uses the order rule at dimension reduction and at backwards selection. It places no bound of the form (1) on arbitrary clique-free graphs. This is a written argument without independent review or Lean verification.
