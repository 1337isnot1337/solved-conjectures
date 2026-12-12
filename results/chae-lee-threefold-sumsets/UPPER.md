# An upper bound by counting complements

This supplement is independent of the disproof. It uses a [separate written result on forbidden sums](https://github.com/1337isnot1337/solved-conjectures/blob/702da91b92c31c90afb404441943be0cf81340c4/research/random-cayley-independence/FORBIDDEN-SUMS.md) from [issue 1378](https://github.com/1337isnot1337/solved-conjectures/issues/1378). That argument extends work of [Shouqiao Wang on Erdős 788](https://github.com/ShouqiaoW/erdos/blob/1b1acc32a856fa94a598b5c1bb0ae29c8086714d/788/paper.pdf) and has no independent review here. We state the input explicitly.

Let $G$ be any finite abelian group of order $n$. Put $L=\log(2n)$ and $E=L^{2/3}(\log(2L))^{1/3}$. The forbidden-sums result gives, for each $1\le s\le n$, a set $T_0$ of size $s$ such that

```math
 |X|>(n/s)\exp(CE)
 \quad\Longrightarrow\quad
 T_0+(X\mathbin{\widehat +}X)=G .
```

The hat requires distinct elements in that pair, and $C$ is an absolute constant. Take $s=\lceil\sqrt n\exp(CE)\rceil$, so that $s=o(n)$.

Suppose $A\ne\varnothing$ and $kA$ avoids $T_0$, for any $k\ge2$. Fix $a\in A$. If $|A|>\sqrt n$, apply the displayed implication to $X=-A$ and the element $(k-2)a$. We obtain $t-x-y=(k-2)a$ for some $t\in T_0$ and distinct $x,y\in A$. Thus $t\in kA$, a contradiction.

Write $m=\lceil\sqrt n\rceil$. All complements of $kA$ containing $T_0$ therefore come from inputs of size at most $m$. Their number is at most $(m+1)n^m$, including the empty input. But for all sufficiently large $n$,

```math
 \binom{n-s}{4m}
 \ge \left(\frac{n-s}{4m}\right)^{4m}
 >(m+1)n^m .
```

Consequently at least one set obtained by adding $4m$ points to $T_0$ is not the complement of any $kA$. This gives

```math
 f_k(G)\lt s+4m\le\sqrt n\exp(O(E)).
```

This implication needs no condition on the kernel of multiplication by $k$. Combined with the lower construction, it gives the exponent $1/2$ for $k=3$ in the stated families. It leaves a gap for $k\ge4$.
