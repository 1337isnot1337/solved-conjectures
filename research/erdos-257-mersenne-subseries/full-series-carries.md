# Unconditional prefix survival for all large scales

**Theorem.** There is an absolute $\delta>0$ such that for every sufficiently large integer $N$, all the targets

```math
 x=j2^{-2N},\qquad 1\le j\le2^N,
```

survive through depth $K=\lfloor N^{1+\delta}\rfloor$ for the full reciprocal Mersenne weights. In particular this includes $2^{-N}$ for every sufficiently large $N$. For each target there is a prefix $F\subseteq[1,K]$ with

```math
 \sum_{n\in F}\frac1{2^n-1}\ \le x\le
 \ \sum_{n\in F}\frac1{2^n-1}+\sum_{n>K}\frac1{2^n-1}.
```

The proof uses the [polynomial reset-gap estimate](polynomial-reset-gaps.md). The digit and carry identities follow Hong's method. We exploit that candidate support exponents exceed $N$, and retain the full infinite series in the endpoint comparison. [Hong](https://doi.org/10.5281/zenodo.23287959).

## Carries with an arbitrary continuation

Write $M=2N$. Use no support through index $N$. Choose the bits $\epsilon_{N+1},\ldots,\epsilon_M$ to represent $(j-1)2^{-M}$ in ordinary binary. Thus $x=\sum_{n\le M}\epsilon_n2^{-n}+2^{-M}$. Given any continuation $\eta$ of these bits, put

```math
 S_i=\sum_{h\mid i,\ h\ge2}\eta_{i/h},\qquad
 B_k=\sum_{t\ge0}2^{-t-1}S_{k+t},\qquad c_k=\lfloor B_k\rfloor.
```

The initial zeros imply $S_i=0$ for $i\le M$ and, for every continuation,

```math
 B_{M+1}\le 2^{2N}\sum_{n>N}\sum_{h\ge2}2^{-hn}
 =\sum_{h\ge2}\frac{2^{-(h-2)N}}{2^h-1}\le2/3.
```

Hence $c_{M+1}=0$. By $2B_k=S_k+B_{k+1}$ one has $c_k=\lfloor(S_k+c_{k+1})/2\rfloor$. Define $b_k=1+2c_k-S_k-c_{k+1}$, which lies in $`\{0,1\}`$. Telescoping the carry identity gives

```math
 \sum_{n\ge1}\frac{\eta_n}{2^n-1}
 =x+\sum_{k>M}(\eta_k-b_k)2^{-k}.
```

Indeed the proper-harmonic contributions are $\sum_{k>M} S_k2^{-k}$, and the endpoint terms telescope because $c_{M+1}=0$ and $c_k=O(k)$.

## Selecting the bits through depth K

At step $M<k\le K$ the digits through $k-1$ have been fixed. All the integers $S_i$ with $i<2k$ depend only on these digits. Take $r=\lceil 4k/N\rceil$. By the polynomial gap estimate there is a $q$ with $k<q\le2k$ and $U_r(q)\le3/4$. Indeed $Cr^D<k-1$ for all sufficiently large $N$ and $M<k\le K$, on taking, for example, $\delta=1/(2\max(D,1))$.

At $i=q+t$ for $0\le t\le k$, every nonzero contribution to $S_i$ has exponent $i/h>N$, so $h<i/N\le3k/N\le r$ and $S_i\le d_r(i)$. The rest of $B_q$ is bounded using $S_{q+t}\le q+t$. It follows for every continuation that

```math
 B_q\le U_r(q)+\sum_{t>k}(2k+t)2^{-t-1}
 \le 3/4+(3k+2)2^{-k}<1.
```

Consequently $c_q=0$ for all continuations. The backward recursion from $q$ uses only the known $S_i$ to determine $c_{k+1}$ and $c_k$ (also when $q=k+1$). Thus $b_k$ has the same value for every continuation. Set $\epsilon_k=b_k$. This produces consistent bits through $K$.

Take a continuation with all zeros beyond $K$ in the telescoping identity. It gives a full-weight prefix sum at most $x$. The continuation with all ones gives the opposite inequality since every $b_k$ is zero or one. The two sums are precisely the endpoints in the theorem. All these rational targets have even reduced denominator, so attaining any one of them at every depth would refute #257. The bound proved here permits $N$ to grow and gives finite depth for each fixed $N$.
