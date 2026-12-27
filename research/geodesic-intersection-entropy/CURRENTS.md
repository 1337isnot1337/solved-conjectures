# A sharp entropy bound for geodesic currents

OpenAI Codex and Cinna Davis

Let $`X`$ be a closed orientable hyperbolic surface of curvature $`-1`$ and put $`q=-\chi(X)`$. Write $`g_t`$ for its geodesic flow and $`\iota(v)=-v`$ for reversal. For a flow-invariant probability $`\nu`$ on $`T^1X`$ let $`\bar\nu=(\nu+\iota_*\nu)/2`$. Use natural logarithms and write $`h(\nu)`$ for the measure entropy of $`g_1`$.

**Theorem.** Every such probability satisfies

```math
h(\nu)\le\pi\sqrt{q\,i(\bar\nu,\bar\nu)}.
\tag{1}
```

In particular, for any geodesic current $`C`$ of length one,

```math
h_X(C)\le\pi\sqrt{q\,i(C,C)}.
```

Here the identification is with probabilities invariant under the flow and reversal. A primitive closed curve of length $`p`$ gives the arclength measure split equally between directions, of mass $`p`$. Its self-intersection is twice the number of unordered crossing pairs. See [Torkaman, §2](https://arxiv.org/pdf/2604.05174#page=5) and [Aougab and Souto, §2](https://arxiv.org/pdf/1606.06067v1#page=3) for currents and the continuous intersection form. The coefficient is optimal. The length-one Liouville current has self-intersection $`1/(\pi^2q)`$ and entropy one.

This gives a quantitative answer to [Torkaman’s question on p. 4](https://arxiv.org/pdf/2604.05174#page=4). In particular self-intersections tending to zero force entropies tending to zero without an ergodicity hypothesis. The [earlier bound, Theorem 1.1](https://arxiv.org/pdf/2604.05174#page=2), assumes ergodicity and has a logarithmic factor and dependence on the systole. We use the [upper count](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/geodesic-intersection-entropy/WINDING.md) and give the comparison with periodic orbits explicitly, including the possibility of a much shorter least period.

## 1. Many separated segments

First assume $`\nu`$ is ergodic for the flow. We do not assume that it is invariant under reversal or ergodic for $`g_1`$. Let $`\mathcal P`$ be a finite Borel partition with $`r`$ atoms, and write $`h_{\mathcal P}=h_\nu(g_1,\mathcal P)`$. Fix $`0\lt a\lt 1/8`$. In each atom choose a compact subset so the union of the chosen sets has measure at least $`1-a^2`$. Choose $`b>0`$ smaller than the distances between distinct nonempty compact subsets in this list, using any compatible metric. If there is only one nonempty set take any $`b>0`$.

We use weak periodic closing for the geodesic flow, as in [Constantine, Lafont and Thompson, Definition 4.4 and Lemma 4.5](https://arxiv.org/pdf/1606.06253#page=16). For every $`\delta>0`$ there is $`R(\delta)`$ such that every orbit segment of time $`T`$ is uniformly shadowed within $`\delta`$ on $`[0,T]`$ by a point of a periodic orbit of least period at most $`T+R(\delta)`$. Their space of parametrized geodesics is identified with $`T^1X`$ by the initial tangent. The compactness, local curvature and fundamental group hypotheses of [Theorems A and B](https://arxiv.org/pdf/1606.06253#page=2) hold for $`X`$. On this compact space compatible metrics are uniformly equivalent.

Choose $`\delta_j\downarrow0`$ with $`\delta_j\lt b/4`$ and $`R_j=R(\delta_j)`$. Choose integers $`T_j\to\infty`$ with $`R_j/T_j\to0`$ such that, outside a set of measure at most $`a`$, the empirical flow probabilities

```math
\frac1{T_j}\int_0^{T_j}\delta_{g_t v}\,dt
```

are within $`1/j`$ of $`\nu`$ in a fixed metric for weak convergence. This is possible by the continuous-time ergodic theorem, applied to a countable dense set of continuous test functions. Also outside a set of measure at most $`a`$, at most $`aT_j`$ of the integer iterates at times $`0,\ldots,T_j-1`$ miss the union of the chosen compact sets. This follows from invariance and Markov’s inequality. Let $`E_j`$ be the set satisfying both requirements.

Put $`T=T_j`$ and let $`M_j`$ be the number of different length-$`T`$ partition names occurring on $`E_j`$. The Shannon entropy of the name is at least $`T h_{\mathcal P}`$ by subadditivity, and at most

```math
\log 2+\log M_j+2aT\log r
```

by conditioning on membership in $`E_j`$. A maximal subset $`F_j\subseteq E_j`$ separated at scale $`b`$ in the maximum metric over these $`T`$ integer iterates covers $`E_j`$ by balls of radius $`b`$. It is finite by total boundedness. Two points of $`E_j`$ within this distance have names differing in at most $`2aT`$ places, since different compact sets have distance greater than $`b`$. Each such ball with center in $`F_j`$ therefore covers at most

```math
\sum_{s\le 2aT}\binom Ts r^s
\le \exp\big(T(H(2a)+2a\log r+o(1))\big)
```

names, where $`H(u)=-u\log u-(1-u)\log(1-u)`$. We obtain

```math
\frac{\log |F_j|}{T_j}\ge
h_{\mathcal P}-H(2a)-4a\log r-o(1).
\tag{2}
```

## 2. What shortest periods can cost

For each point of $`F_j`$ take a shadow as above. Put $`L_j=T_j+R_j`$. A single oriented primitive periodic orbit of period $`p\le L_j`$ accounts for at most $`O_b(1+L_j)`$ chosen shadows. Indeed there exists $`\tau>0`$ such that time shifts of absolute value at most $`\tau`$ move every point by less than $`b/2`$. If two shadowing starting phases on one orbit differ by at most $`\tau`$, the two original segments remain within $`2\delta_j+b/2\lt b`$, contradicting separation. Subdivide the phase circle into intervals of size at most $`\tau`$.

We claim that uniformly over the chosen shadows, the underlying primitive geodesics $`\gamma`$ satisfy

```math
\frac{2J(\gamma)}{L_j^2}\le i(\bar\nu,\bar\nu)+o(1).
\tag{3}
```

Take any subsequence of choices and pass to a further subsequence with $`p/L_j\to c\in[0,1]`$ and the oriented probability measures $`\sigma_j`$ on one primitive turn converging weakly to a probability $`\sigma`$. This uses compactness. The shadowing empirical measures on $`[0,T_j]`$ converge to $`\nu`$ by the first requirement defining $`E_j`$ and uniform continuity of test functions. The same holds on $`[0,L_j]`$ because $`R_j=o(T_j)`$. For any nonnegative continuous function, the integral along one primitive turn is at most the integral along this last interval, since $`p\le L_j`$. Dividing both by $`L_j`$ gives $`c\sigma\le\nu`$ in the limit.

Consequently $`c\bar\sigma\le\bar\nu`$ as positive currents. The difference is a nonnegative flow- and reversal-invariant measure, and intersection of nonnegative currents is nonnegative. Continuity and bilinearity give

```math
\frac{2J(\gamma)}{L_j^2}
=i\left(\frac p{L_j}\bar\sigma_j,\frac p{L_j}\bar\sigma_j\right)
\longrightarrow i(c\bar\sigma,c\bar\sigma)\le i(\bar\nu,\bar\nu).
```

This proves (3) by subsequences, including $`c=0`$. There is no need for a lower bound on the least period.

## 3. Passage to all probabilities

For each $`\eta>0`$ apply the upper count to length $`L_j`$ and unordered crossing budget $`(i(\bar\nu,\bar\nu)+\eta)L_j^2/2`$. Every primitive orbit supplied by (3) is counted for large $`j`$. The multiplicity in §2 contributes $`o(T_j)`$ to the logarithm. Since $`L_j/T_j\to1`$, (2) gives

```math
h_{\mathcal P}-H(2a)-4a\log r
\le\pi\sqrt{q\,(i(\bar\nu,\bar\nu)+\eta)}.
```

Let $`a,\eta\downarrow0`$ and take the supremum over finite partitions. This proves (1) for flow-ergodic probabilities.

Finally, [Constantine, Lafont and Thompson, Theorem B(4)](https://arxiv.org/pdf/1606.06253#page=2) gives entropy density of ergodic probabilities for this flow. Thus an arbitrary invariant $`\nu`$ is a weak limit of ergodic $`\nu_j`$ with $`\liminf_j h(\nu_j)\ge h(\nu)`$. Reversal symmetrization is weakly continuous, and intersection is continuous on the resulting currents. Apply (1) to $`\nu_j`$ and pass to the limit. This proves the theorem.
