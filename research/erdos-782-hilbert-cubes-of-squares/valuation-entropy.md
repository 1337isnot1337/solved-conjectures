# A uniform entropy bound for valuations of subset sums

**Partial theorem for Solymosi's conjecture.** In an integer square-valued cube presentation of dimension $d\ge2$, every direction $h$ and the common sum $S$ of opposite vertices satisfy

```math
d\le 30\omega(\lvert h\rvert),\qquad d\le 1+30\omega_1(S).
```

Here $\omega$ counts distinct prime divisors and $\omega_1$ counts those congruent to one modulo four. For a cube with distinct vertices the respective bounds improve to $1+15\omega(\lvert h\rvert)$ and $1+15\omega_1(S)$. This is an elementary proof with explicit constants of two of the [multiplicative-rank bounds](multiplicative-ranks.md). It applies with repeated vertex sums and requires no height estimate. The unrestricted prime supports are the remaining obstacle for this approach.

## Entropy of one valuation

Write $H$ for Shannon entropy in bits and define $v_p(0)=\infty$. For any prime $p$, integers $a_0,\ldots,a_n$, and independent fair bits $B_i$, put

```math
X=a_0+\sum_{i=1}^n a_i B_i.
```

**Lemma.** $H(v_p(X))<14$. In particular, the bound is independent of the number of bits, the prime and the coefficients, even when zero occurs with positive probability.

First, two counting facts will be needed.

1. For an affine sum of $m$ bits, the number $k$ of distinct finite valuations it attains is at most $2(m+1)\log_2(2(m+1))$. Choose a vector $(1,B_1,\ldots,B_m)$ for each attained finite valuation. Their $2^k$ subset sums as integer vectors are distinct: a collision would give a relation with coefficients $0,\pm1$ among integers of different finite valuations, which cannot vanish. Hence $2^k\le(k+1)^{m+1}$. With $n'=m+1$, the function $\log_2(x+1)/x$ decreases for positive $x$. At $x=2n'\log_2(2n')$ one has $2^{x/n'}=(2n')^2>x+1$, yielding the assertion.
2. In a cyclic group, suppose $m\ge1$ bit coefficients have orders at least $M$. After conditioning on all other bits, the mass at any point is at most $1/M+\sqrt{2/(\pi m)}$. Indeed, on the cyclic group of order $Q$, Fourier inversion bounds the mass by the average over $k$ modulo $Q$ of the product of $\lvert\cos(\pi k a_i/Q)\rvert$. Hölder bounds this average by the geometric mean of the individual averages of their $`m`$th powers. For an element of order $b\ge M$, its average is $b^{-1}\sum_{j=0}^{b-1}\lvert\cos(\pi j/b)\rvert^m$. The inequality $\cos x\le e^{-x^2/2}$ on $[0,\pi/2]$ follows by integrating $\tan x\ge x$. Bounding the decreasing Gaussian sum beyond the zero residue by its integral on each of the two sides gives at most $1/b+\sqrt{2/(\pi m)}$. This proves the bound. For sharper general results see [Juškevičius and Šemetulskis](https://arxiv.org/abs/1707.01085).

List the attained valuations in increasing order, with infinity last when it occurs. Let $j(v)$ be the index starting at one and $\delta(v)=\Pr(v_p(X)\ge v)$. We claim

```math
j(v)\le 28\delta(v)^{-2}\bigl(1+\log_2(1/\delta(v))\bigr).
```

For a finite attained value use $t=v$. For the infinity atom choose an integer $t$ strictly larger than all attained finite valuations; if there are none take $t=1$. Then $\delta=\Pr(X=0\bmod p^t)=\delta(v)$. Put $L=\lceil\log_p(2/\delta)\rceil$ and retain the coefficients with $v_p(a_i)\le t-L$. In the group modulo $p^t$ they have order at least $2/\delta$. Fact 2 shows that their number $m$ is at most $8/(\pi\delta^2)<3/\delta^2$; the bound holds also when none were retained.

All other coefficients vanish modulo $p^{t-L+1}$ when $t-L+1>0$. Thus every attained valuation strictly below $t-L+1$ is a valuation of the affine sum of just the retained bits, with its original constant. If $t-L+1\le0$ there are no such lower valuations. Fact 1 bounds their count, and at most $L$ further finite levels up to $t$ and one infinity atom need be counted. Set $u=\log_2(1/\delta)$. Since $m+1\le4\delta^{-2}$ and $L\le2+u$, the index is at most

```math
8\delta^{-2}(3+2u)+3+u\le28\delta^{-2}(1+u).
```

For the random attained valuation $V$, one has $\Pr(\delta(V)\le x)\le x$ for $0\le x\le1$: this event is empty or a terminal segment of mass at most $x$. Integration gives $\mathbb E\log_2(1/\delta(V))\le1/\ln 2$. The index bound and Jensen's inequality now give

```math
\mathbb E\log_2 j(V)
\le \log_2 28+2/\ln 2+\log_2(1+1/\ln 2).
```

Compare the index distribution with the probability law proportional to $j^{-5/4}$ on the positive integers. Nonnegativity of relative entropy bounds $H(V)$ by $\log_2 5+(5/4)\mathbb E\log_2 j(V)$, since $\sum_{j\ge1}j^{-5/4}\le5$ by the integral test. The displayed upper bounds give less than 14 bits.

## Entropy supplied by the cube

For a square-valued presentation with $n\ge1$ positively oriented directions and independent fair choices at its coordinates, the random vertex has entropy at least $(n+1)/2$ bits. The first direction contributes one bit. Before adding any next direction $s$, take the current vertex $T$ and the new independent bit $B$. The support of $T$ breaks into chains at spacing $s$ of length at most two, since a chain of length three would produce a four-term progression of distinct squares in the enlarged support. On a two-element chain only the middle output of $T+sB$ has ambiguous last bit; its mass is exactly half the total mass on that chain. On a singleton the bit is determined. Thus $H(B\mid T+sB)\le1/2$ and $H(T+sB)=H(T)+1-H(B\mid T+sB)\ge H(T)+1/2$. This argument uses the actual vertex multiplicities. In the proper case the entropy is exactly $n$.

## Applying both estimates

Orient the edges positively and let $T$ be a random vertex of the complementary face to $h$. The positive divisor $F=\sqrt T+\sqrt{T+h}$ of $h$ determines $T$ by $4T=(F-h/F)^2$. For each $p\mid h$, the valuation $v_p(4T)$ leaves at most two choices for $v_p(F)$: when the two factors have unequal valuations their smaller valuation is $v_p(4T)/2$, and otherwise both are $v_p(h)/2$. At $T=0$ the two factors are equal. The lemma and the conditional entropy bound for a two-element set give $H(v_p(F))<15$. Since all these exponents determine $F$, subadditivity gives $H(T)\le15\omega(h)$. Apply the preceding lower bound to the $d-1$ directions of this face.

For the opposite sum take a random vertex $T$ of the entire cube and put $D=2T-S$. Write $x=\sqrt T$, $y=\sqrt{S-T}$ and $z=(x+iy)/(x-iy)$. As in the [Gaussian factorization](multiplicative-ranks.md), for a chosen prime $\pi_p$ over each split prime $p\mid S$ one has

```math
z=\pm i^{v_2(S)}
\prod_{p\mid S,\ p\equiv1\bmod 4}
(\pi_p/\bar\pi_p)^{j_p}.
```

The integer $j_p$ is the valuation of $z$ at $\pi_p$. From $D=(S/2)(z+z^{-1})$ it follows that $v_p(D)=v_p(S)-\lvert j_p\rvert$ when $j_p\ne0$, while $v_p(D)\ge v_p(S)$ when $j_p=0$. Thus $v_p(D)$ determines $\lvert j_p\rvert$, including when $D=0$. The lemma bounds $H(j_p)<15$. The exponents and a single sign determine $D$ and $T$, so $H(T)\le1+15\omega_1(S)$. Comparing with the full cube entropy finishes the proof.
