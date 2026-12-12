# Quadratic updates and a bound for each sequence of frequencies

Let $\mathcal H$ be any finite-dimensional complex Hilbert space. The operations below need not commute. All norms on operators are spectral norms. All logarithms are binary.

Partition the lags $1,\ldots,s$ into consecutive groups $I_h$ of lengths $k_h$, with right endpoints $S_h$. Write $g(i)=h$ for $i\in I_h$ and $g(0)=0$. Let $c_1,\ldots,c_T$ be a word on the group indices. At time $t$ we are given contractions $U_t(y)$ on $\mathcal H$, indexed by $k_{c_t}$ bits, such that
```math
 \left\|\mathbb E_y U_t(y)\right\|\le 2^{-b_{c_t}/2}.
```
They may be different at different occurrences of a letter.

## The experiment

Choose $s$ independent uniform initial bits $z_1,\ldots,z_s$, followed by independent uniform bits $x_1,\ldots,x_T$. Use $x_j=0$ for $j\le0$. At time $t$ update the bits by
```math
 z_i\ \leftarrow\ z_i+x_t x_{t-i}\pmod 2,\qquad 1\le i\le s .
```
Apply $U_t$ with argument the current bits of $I_{c_t}$. We bound the norm of the average product, with the latest operation on the left.

## Expansion into paths

Use the orthonormal characters $(-1)^{a\cdot z}$ for the uniform probability measure on $z$. Let $r(a)$ be the last nonzero index of $a$, with $r(0)=0$. Denote by $P_i$ the projection retaining exactly the characters of last index $i$. In particular $P_0$ projects onto constants in $z$. Pushing a vector-valued function forward by the register translation at time $t$ acts in these coordinates by the phase
```math
 (-1)^{x_t\sum_{j=1}^s a_jx_{t-j}} .
```
Multiplication by $U_t$ in the original coordinates is contractive. Starting at a constant function and projecting back onto constants computes the average over the initial register bits, as translations preserve uniform measure.

Resolve the identity after each operation by these projections. One term uses
```math
 r_0=0,\quad r_1,\ldots,r_{T-1}\in\{0,\ldots,s\},\quad r_T=0,
```
with $P_{r_t}$ immediately after $U_t$. Put $p_t=g(r_t)$. Discard a zero term. The update preserves every Fourier coordinate. The multiplication can change the frequency only on $I_{c_t}$, so
```math
 r_{t-1}\ne r_t\quad\Longrightarrow\quad
 c_t=\max(p_{t-1},p_t).
```
If $c_t>\max(p_{t-1},p_t)$, both projections force frequency zero on $I_{c_t}$. Between them, the multiplication compresses to its average on that group, of norm at most $2^{-b_{c_t}/2}$. This uses the whole frequency subspace at once. There is no factor for the number of characters of a given last index.

For the path define
```math
 \begin{split}
 B&=\sum_{t:\ c_t>\max(p_{t-1},p_t)} b_{c_t},
 \\ V&=\sum_{t=1}^T(r_t-r_{t-1})_+,\qquad
 Z=\#\{t: r_{t-1}=0\}.
 \end{split}
```

**Path estimate.** After averaging over $x$, the contribution of the path has norm at most
```math
 2^{-T/2}\,2^{(V+Z-B)/2}.
```

## Exact contraction at a positive lag

We give the memory accounting, including both ends of the word. At time $t$ the phase uses only the past bits from $t-r_{t-1}$ up to $t-1$. Define
```math
 d_t=t-r_{t-1}\quad(1\le t\le T+1),\qquad
 a_t=\min_{t\le j\le T+1}d_j,\qquad A_t=\max(1,a_t).
```
Before step $t$ retain precisely the interval $[A_t,t-1]$ of past bits and afterwards $[A_{t+1},t]$. Marginalize every dropped bit by averaging. This is legitimate since all subsequent operators on this path ignore it. The intervals start and end empty.

Use the $L^2$ norm for uniform counting probability on the retained bits, tensored with the Fourier space and $\mathcal H$. Introducing the fresh independent $x_t$ by constant extension is isometric. Dropping bits by averaging is contractive. Suppose $a_{t+1}>a_t\ge1$ and $r_{t-1}>0$. The suffix minimum is attained at $t$, so $A_t=a_t=d_t$ and the bit $u=x_{d_t}$ is dropped. Its coefficient in the exponent is precisely $x_t$ on the whole input projection. For fixed other retained bits and frequency, introducing the new bit $v=x_t$, multiplying by the phase and averaging $u$ therefore applies, up to a diagonal sign on the output,
```math
 f\longmapsto \left(v\mapsto\tfrac12\sum_{u=0}^1(-1)^{uv} f(u)\right).
```
This is $1/\sqrt2$ times a unitary. The other dropped bits can be averaged afterwards. The projected multiplication acts only on the register and $\mathcal H$, so may be done after these averages. This gives the factor $2^{-1/2}$ **in addition** to any compression in $B$.

For clarity about the left boundary, we can equivalently count untruncated suffix minima $a_t$. For each exceptional time with $a_{t+1}>a_t$ but $a_t<1$, the contraction argument can fail because $x_{a_t}$ is fixed. Count this as a lost step. The losses from this source and the times when $a_{t+1}=a_t$ total at most $V$, as follows.

The $d_t$ satisfy $d_1=1$, $d_{T+1}=T+1$. Of the integers $1,\ldots,T$, each distinct value attained as a suffix minimum $a_t$ gives a separate step with $a_{t+1}>a_t$ and $a_t\ge1$ by taking its last occurrence. Whenever a value is missing the nondecreasing sequence $a_t$ must jump over it. A strict jump has $a_t=d_t$ and $a_{t+1}\le d_{t+1}$, so it misses at most
```math
 (d_{t+1}-d_t-1)_+=(r_{t-1}-r_t)_+
```
integers. Summing gives $V$ since the endpoints of $r$ agree. At most $Z$ further steps have zero incoming lag. Thus we get at least $T-V-Z$ contractions and the asserted estimate.

The [summation argument](summation.md) controls the sum of these bounds by imposing separation between equal letters. The update uses just one fresh bit per time, regardless of $s$.
