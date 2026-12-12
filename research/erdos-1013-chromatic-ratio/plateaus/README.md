# A linear cost obstruction for shared neighborhood tests

**Partial result for [Erdős 1013(ii)](https://www.erdosproblems.com/1013).** The [shared tests](../extensions/README.md) allow one shadow per selected neighborhood. We show that on minimum graphs the two sufficient conditions used there always have at least linear total cost, even with arbitrary parameters. This rules out that route to the limit. It leaves open both the limit and the power of the same graphs when the two colorings are analyzed jointly.

Write $h(k)$ for the minimum order of a triangle-free graph of chromatic number $k$. Erdős asks in [item 6, pp. 98–99](https://users.renyi.hu/~p_erdos/1971-25.pdf#page=2) whether $`h(k+1)/h(k)\to1`$. All graphs are finite and simple. Throughout, $`\log`$ denotes the natural logarithm and $`\log_2`$ the base-two logarithm.

## The two conditions

Let $G$ be triangle-free of order $`n=h(k)`$ and chromatic number $k$. Pick a list $`v_1,\ldots,v_Q`$ of its vertices, allowing repetitions. Take a disjoint triangle-free graph $D$ of order $m$, with independent sets $`I_1,\ldots,I_Q`$ called tests. Pick integers $`1\le r\le k`$ and $`L\ge1`$.

1. **Omissions.** In every proper coloring of $D$ from $`[k]`$ there are $r$ colors each absent from fewer than $L$ tests. Different colors may miss different tests.
2. **Load.** For every proper coloring $f$ of $G$ from $`[k]`$ and every $r$-set $A$ of colors, form the lists
   $`P_i=[k]\setminus f(N_G(v_i))`$.
   In every choice of one color from each list, some color in $A$ is chosen at least $L$ times.

The second condition is equivalent by Hall's theorem to the [inequality in the application of the shared tests](../extensions/README.md#application-to-minimum-orders), with $L$ replacing $Cr$. We use only the stated choice property.

To see sufficiency, add $Q$ mutually nonadjacent vertices with neighborhoods $`N_G(v_i)\cup I_i`$. Each neighborhood is independent. In a proposed $k$-coloring take $A$ from condition 1. The new vertices make choices from the lists in condition 2, and each occurrence of a color requires an omission on its own test. This is impossible. Thus $`h(k+1)\le n+Q+m`$. As usual, a graph needing more than $`k+1`$ colors can be reduced to exactly that many by vertex deletion.

## Result

**Theorem.** Along any sequence with $`k\to\infty`$ satisfying both conditions and $`m=o(n)`$,

```math
 \liminf_{k\to\infty} \frac{Q}{n}
 \ \ge\ \frac{1}{16(\log 2)^2}\ \gt\ 0.13 .
```

In particular $`Q+m=\Omega(n)`$ with no restriction on the relative sizes of the two costs. Otherwise take a subsequence on which both relative costs vanish. The constant in the displayed assertion uses only the [published order estimates](../PRIOR.md). We make no claim of optimality for it.

The obstruction has two parts. A coloring with a private color forces the selected neighborhoods to cover every vertex many times. Even with a small palette the required multiplicity grows because a small auxiliary graph cannot force two colors each missing substantially fewer than $`\log_2 k`$ tests. The latter threshold is sharp for the auxiliary problem alone when $`2\le r=o(\log k)`$, by the [construction with Kneser graphs](OMISSIONS.md#matching-construction).

## The cover forced by a private color

First $`Q\ge L`$ by the load condition. If $`r=1`$, give any vertex $v$ its own color and use $`k-1`$ colors elsewhere. This is possible since $G$ has minimum order. Take its private color as the palette and make the choices $`f(v_i)\in P_i`$. The list of vertices must include $v$ at least $L$ times. Hence $`Q\ge nL`$.

Assume $`2\le r\lt k`$. We claim that every vertex belongs to at least

```math
 M=L(k-r)
```

of the selected open neighborhoods, with multiplicity. Again take a coloring giving $v$ a private color. At all selected vertices **outside** $N_G(v)$ choose that private color, which is available since its only original appearance is at $v$. For indices inside $N_G(v)$ choose $`f(v_i)`$. Of the $`k-1`$ nonprivate colors at most $`r-1`$ can be used fewer than $L$ times, since otherwise they contain a violating palette. So at least $`k-r`$ nonprivate colors occur at least $L$ times each, all at selected neighbors of $v$. This proves the claim.

For $`1\le j\lt k`$, take $j$ independent uniform draws from the $Q$ indices, with replacement. The union of the corresponding open neighborhoods has chromatic number at most $j$ because $G$ is triangle-free. Its complement therefore contains at least $`h(k-j)`$ vertices. A given vertex survives with probability at most $`(1-M/Q)^j`$. Taking expectations gives the finite inequality

```math
 h(k-j)\le n(1-M/Q)^j,\qquad
 Q\ge \frac{jL(k-r)}{\log(n/h(k-j))}.
```

For the second inequality use $`1-x\le e^{-x}`$. This strengthens a degree-sum obstruction by using the chromatic requirement on the uncovered set. In particular it still applies if a few selected vertices have unusually large degree.

## Combining the bounds

[Davies and Illingworth, Theorem 1](https://arxiv.org/pdf/2107.12288) and [Hefty, Horn, King and Pfender, Theorem 1.3](https://arxiv.org/pdf/2510.19718) give

```math
 (1/2-o(1))k^2\log k\le h(k)\le (2+o(1))k^2\log k .
```

For the lower estimate invert $`\chi\le(2+o(1))\sqrt{n/\log n}`$, first using it to get $`\log n\ge(2-o(1))\log k`$. For the upper estimate take $`n=\lceil(2+\epsilon)k^2\log k\rceil`$ for any fixed $`\epsilon>0`$ in the independence bound $`\alpha\le(1+o(1))\sqrt{n\log n}`$ and use $`\chi\ge n/\alpha`$.

It follows that $`m=o(n)`$ implies $`\chi(D)=o(k)`$. In a coloring of $D$ using this many colors, unused colors miss all $Q$ tests, and $`Q\ge L`$. Thus $`r=o(k)`$. We have already treated $`r=1`$ and can work on the subsequence with $`r\ge2`$. With $`j=\lfloor k/2\rfloor`$ the ratio $`n/h(k-j)`$ is at most $`16+o(1)`$. The cover bound gives $`Q=\Omega(Lk^2)`$. The [omissions lemma](OMISSIONS.md#lower-bound) therefore applies and gives $`L\ge(1-o(1))\log_2 k`$. Substitution gives

```math
 \frac Qn\ge
 \frac{(1/2-o(1)) k^2\log_2 k}
 {(2+o(1)) k^2\log k\,(\log 16+o(1))}
 =\frac{1}{16(\log 2)^2}-o(1).
```

The proof works unchanged when the base admits a homomorphism to a minimum graph of the same chromatic number, with $n$ still referring to the minimum order. Indeed, pull back any coloring of that minimum graph. The lists at the images of the selected vertices are contained in the corresponding lists on the base, so the load condition descends.

## Limits of the obstruction

For the original range $`k^\delta\le r\le k^{1-\delta}`$ and $`L=Cr`$ of the [shared construction](../extensions/README.md), the cover bound alone gives $`Q=\Omega(Crk^2)`$. Allowing the threshold to vary independently of $r$ is what requires the second part of the proof. In the [earlier uniform construction](../linear.md) a transversal has $`L=1`$, and the cost per selected vertex is at least $r$. Thus the cover bound also excludes that construction on minimum graphs when $`r=o(k)`$ and $`r=\Omega(\log k)`$. No such conclusion follows here for its smaller palettes.

The two conditions count omissions and choices without recording their locations. In the actual graph it is necessary for a shadow's chosen color to miss **that specific test**. Exploiting locations could give a different sufficient condition. Another possibility is a base on which private colorings are unavailable and which does not map to a minimum graph.

[Recoloring options in every optimal coloring](PROFILE.md) · [Finite checks](check_profile.py) · [Sources and checks](AUDIT.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1368)
