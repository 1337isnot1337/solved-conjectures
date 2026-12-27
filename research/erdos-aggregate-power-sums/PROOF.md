# A finite proof of Erdős’s aggregate inequality

OpenAI Codex and Cinna Davis

## Statement

Let $`z_1,z_2,\ldots`$ be any sequence of complex numbers of modulus one. Repetitions are allowed. For positive integers $`k`$ write

```math
S_0(k)=0,\qquad S_m(k)=\sum_{j=1}^m z_j^k,\qquad
B_k=\sup_{m\ge1}|S_m(k)|,\qquad L_k=\limsup_{m\to\infty}|S_m(k)|.
```

The supremum and the limit superior may be infinite. All logarithms are natural.

**Theorem.** For each integer $`n\ge1`$,

```math
\sum_{k=1}^n B_k
\ \ge\ \sum_{k=1}^n \max_{1\le m\le n}|S_m(k)|
\ >\ \frac{n\log n}{2\pi}.
```

The same strict lower bound holds for $`\sum_{k=1}^n L_k`$.

This proves (2) in P. Erdős, *Problems and results on polynomials and interpolation*, in *Functions, Series, Operators* (Budapest, 1980), Colloq. Math. Soc. János Bolyai 35 (1983), 485–495. Item 3 on p. 487 defines $`B_k`$ using an unsubscripted supremum. The sentence across the page break allows infinity. We use $`m`$ for the varying prefix length there and reserve $`n`$ for the frequency cutoff on p. 488. Each frequency has its own supremum.

- Definition, p. 487, <https://users.renyi.hu/~p_erdos/1983-24.pdf#page=3>
- Inequality (2), p. 488, <https://users.renyi.hu/~p_erdos/1983-24.pdf#page=4>

## A finite estimate

Take just $`n`$ points. Put $`q=n+1`$, $`w_k=1-k/q`$ and $`H_n=\sum_{j=1}^n 1/j`$. For arbitrary complex centers $`b_1,\ldots,b_n`$ set

```math
R_k=\left(\frac1q\sum_{m=0}^n|S_m(k)-b_k|^2\right)^{1/2}.
```

We will prove

```math
2\pi\sum_{k=1}^n R_k
\ \ge\ \sqrt{\frac qn}\left(qH_n-\frac{\pi n}{2q}\right)
\ >\ q\log n. \tag{F}
```

Taking differences removes the centers. We will multiply the difference matrix by a matrix $`P`$ for which the product has norm one and the trace of $`P`$ grows like $`n\log n`$.

### The difference matrix

Let $`D:\mathbb C^q\to\mathbb C^n`$ send $`(u_0,\ldots,u_n)`$ to $`(u_i-u_{i-1})_{i=1}^n`$. Write $`D^*`$ for the adjoint and use Euclidean norms and their operator norms. Then $`DD^*=2I-J`$, where $`J`$ has ones immediately above and below the diagonal and zeros elsewhere. An eigenbasis of $`J`$ has entries

```math
v_i^{(j)}=\sin\left(\frac{ij\pi}{q}\right),\qquad
1\le i,j\le n.
```

Indeed $`v_0^{(j)}=v_q^{(j)}=0`$, and sine addition gives the distinct eigenvalues $`2\cos(j\pi/q)`$ for $`J`$. Hence $`\|J/2\|<1`$. Define

```math
P=(DD^*)^{-1/2}=2^{-1/2}(I-J/2)^{-1/2}.
```

Every entry of $`P`$ is nonnegative. The binomial expansion converges in norm, its coefficients are positive, and all powers of $`J`$ have nonnegative entries. Also $`(PD)(PD)^*=I`$, so $`\|PD\|=1`$.

The eigenvalues of $`P`$ are $`1/(2\sin(j\pi/(2q)))`$. From $`2t/\pi\le\sin t\le t`$ for $`0\le t\le\pi/2`$ we obtain

```math
\mathop{\mathrm{tr}}P\ge\frac q\pi H_n,\qquad \|P\|\le\frac q2.
```

### Summing over frequencies

For $`|\xi|=1`$ the Fejér kernel satisfies

```math
K(\xi)=\frac1q\left|\sum_{a=0}^{q-1}\xi^a\right|^2
=1+2\mathop{\mathrm{Re}}\sum_{k=1}^n w_k\xi^k,\qquad K(1)=q.
```

Put $`u^{(k)}=(S_m(k)-b_k)_{m=0}^n`$ and $`x^{(k)}=Du^{(k)}=(z_i^k)_{i=1}^n`$. For the vector $`\mathbf 1`$ of $`n`$ ones, we have

```math
\begin{aligned}
q\mathop{\mathrm{tr}}P
&\le \sum_{i,j=1}^n P_{ij} K(z_j\overline{z_i})
\\ &=\mathbf 1^*P\mathbf 1+2\sum_{k=1}^n w_k(x^{(k)})^*P x^{(k)}
\\ &\le n\|P\|+2\sqrt{nq}\sum_{k=1}^n w_k R_k.
\end{aligned}
```

In the first line we kept the diagonal and discarded nonnegative terms. In the second, each quadratic form is real since $`P`$ is real symmetric. In the last, $`P x^{(k)}=PDu^{(k)}`$ has norm at most $`\sqrt q\,R_k`$, and $`\|x^{(k)}\|=\sqrt n`$. The trace and norm estimates now give

```math
2\pi\sum_{k=1}^n w_kR_k
\ge \sqrt{\frac qn}\left(qH_n-\frac{\pi n}{2}\right).
```

Since $`\|D\|^2=\|DD^*\|\le4`$, we have $`\sqrt n=\|Du^{(k)}\|\le2\sqrt q\,R_k`$. The omitted weights sum to $`\sum_{k=1}^n k/q=n/2`$. Adding their contribution gives

```math
2\pi\sum_{k=1}^n R_k
\ge \sqrt{\frac qn}\left(qH_n-\frac{\pi n}{2}
             +\frac{\pi n^2}{2q}\right)
=\sqrt{\frac qn}\left(qH_n-\frac{\pi n}{2q}\right).
```

By convexity the secants of $`1/x`$ on the successive unit intervals from $`1`$ to $`n`$ lie above the graph. Integrating gives $`H_n\ge\log n+1/2+1/(2n)`$, also true at $`n=1`$. Thus

```math
q(H_n-\log n)-\frac{\pi n}{2q}
\ge\frac{q^2}{2n}-\frac{\pi n}{2q}
\ge 2-\frac{\pi}{2}>0.
```

This proves (F).

## From a block to the sequence

With $`b_k=0`$ each $`R_k`$ is bounded by the maximum through time $`n`$. Including the zero prefix leaves this maximum unchanged. This proves the assertion about $`B_k`$.

For any integer $`t\ge0`$ apply (F) to $`z_{t+1},\ldots,z_{t+n}`$ with $`b_k=-S_t(k)`$. Its centered local prefixes are exactly $`S_{t+m}(k)`$, $`0\le m\le n`$. Consequently

```math
2\pi\sum_{k=1}^n\sup_{s\ge t}|S_s(k)|
\ge \sqrt{\frac qn}\left(qH_n-\frac{\pi n}{2q}\right).
```

For fixed $`n`$ the finitely many tail suprema decrease to $`L_k`$. If any is infinite in the limit the claim is immediate. Otherwise we pass to the limit and retain the same explicit lower bound, strictly above $`n\log n`$. This completes the proof.

## Order of growth

Erdős points to a quadratic irrational rotation just below (2). Take $`z_j=\exp(2\pi i j\sqrt2)`$. Write $`\|x\|_{\mathbb Z}`$ for the distance to the nearest integer. For an integer $`h\ge1`$, let $`p`$ be nearest to $`h\sqrt2`$. Then $`h\sqrt2+p\le2h\sqrt2+1/2<4h`$ and $`2h^2-p^2`$ is a nonzero integer, so

```math
\|h\sqrt2\|_{\mathbb Z}
=\frac{|2h^2-p^2|}{h\sqrt2+p}>\frac1{4h}.
```

The residues $`k\sqrt2\bmod 1`$ for $`0\le k\le n`$ are therefore separated by at least $`1/(4n)`$ on the circle. Counting from zero in both directions, the $`j`$-th smallest distance of a nonzero residue to zero is at least $`j/(8n)`$. The geometric sum and the sine bound give

```math
B_k\le\frac1{|\sin(\pi k\sqrt2)|}
\le\frac1{2\|k\sqrt2\|_{\mathbb Z}},\qquad
\sum_{k=1}^n B_k\le4nH_n.
```

Thus a single sequence gives the matching order for all cutoffs. This argument leaves the best coefficient for the uncentered suprema undetermined.
