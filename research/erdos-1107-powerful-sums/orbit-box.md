# Signed removal of short directions in the positive integer box

Let $s=r+1$, $a=r+1$, $b=r$, $D=2r+1$, $q=p^h$ with $p\nmid 2ab$, $p\ge s$, and $Y=q^{1/D}$. Use the actual indicator $M_q$ for $F=0\pmod q$ with all coordinates units and every proper subsum nonzero modulo $p$. Fix $0<\beta<1/s^2$ and put $B=Y^\beta$. At the size of the integer target one can choose a **positive integer box** $\mathcal U\times\mathcal V$ with $0<F<2q$ and volume (number of integer tuples)

```math
V\asymp_r Y^{2s}B^{-s^2},\qquad V/q\asymp_r Y^{1-s^2\beta}.
```

For sufficiently large $q$ the entire signed Fourier contribution to the count from the following first-coordinate frequencies is zero if $h\ge2$, and $O_r(V B^s p^{-s/2})=o(V/p)$ if $h=1$. Include all second-coordinate frequencies. In the first block take the union of the complete unit-scaling orbits with representatives $\mathbf m\in\mathbb Z^s$, $1\le|m_i|\le B$ and all $m_i$ units at $p$. The zero frequency contributes $\gg_r V/q$, by the [minimal-fibre count](minimal-subsums.md) and smooth lifting. Positivity of the full count is still open. Each actual solution in this box would be a representation of the specified integer $q$.

### The real box

Take $\alpha=2^{1/s}$, $c_i=\alpha^{i-1}$, and center the $i$-th first interval at $Yc_i$, with half-width $cY B^{-s}$ for a sufficiently small constant $c=c(r)>0$. For each nonzero integer vector $\mathbf m$ of norm at most $B$,

```math
\left|\sum_i m_i c_i\right|\gg_r B^{-(s-1)}.
```

Indeed $T^s-2$ is Eisenstein at two, so the algebraic integer in the sum is nonzero; its other $s-1$ conjugates have size $O_r(B)$. Its integral norm has modulus at least one. The chosen half-width now ensures that every $u\in\mathcal U$ satisfies $0<|\mathbf m\cdot u|\ll_r BY$. Choose second intervals of sufficiently small fixed relative half-width about $Y(s c_i^a)^{-1/b}$. Then $F/q$ is uniformly near one. The lengths of all intervals tend to infinity, establishing the volume estimate, and their coordinates lie between zero and $p^h$.

### Summing an entire frequency orbit

The fibre is unchanged by multiplying all first coordinates by one unit, since this multiplies all monomial values by the same unit. Hence its complete transform $K_q(H,L)$ is constant under $H\mapsto tH$ for $t$ a unit, with $L$ fixed. The sum of the first-block box transforms on an orbit with representative $\mathbf m$ is

```math
\sum_{u\in\mathcal U} c_q(\mathbf m\cdot u),\qquad
c_q(v)=q 1_{q\mid v}-(q/p)1_{q/p\mid v}.
```

The unit action is free because the representative has a unit coordinate. At $h\ge2$ we have $BY=o(\sqrt q)$ and $q/p\ge\sqrt q$. The Ramanujan sum therefore vanishes at every point in the box. This kills each orbit for every $L$ before any estimate of the transform.

For $h=1$, the same size bound gives $c_p(\mathbf m\cdot u)=-1$ everywhere and hence the orbit sum is $-|\mathcal U|$. Sum next over all $L$ by Fourier inversion in the second block. The absolute contribution of a single orbit is bounded by

```math
|\mathcal U|p^{-s}\sum_{v\in\mathcal V}
 \left|\sum_{u\bmod p} M_p(u,v)e_p(\mathbf m\cdot u)\right|.
```

Here $u,v$ in the inner expression are $s$-tuples. If $v$ has a zero coordinate this inner sum vanishes. For unit $v$, expand the prohibited subsums by inclusion-exclusion and use additive multipliers for their equations and the total equation, as in the [nonnegative restriction](minimal-subsums.md). For each fixed set of multipliers the transform factors over the $u_i$. Each one-variable torus sum has phase $m_i u_i+t_i v_i^b u_i^a$. If $t_i=0$ it equals $-1$. Otherwise the polynomial Weil bound is $O_r(\sqrt p)$ since $p\nmid a$ and the leading coefficient is nonzero. Orthogonality averages these products and the number of subset collections depends only on $r$. The inner sum is $O_r(p^{s/2})$. Summing over at most $(2B)^s$ different orbits gives the stated error, smaller than the expected scale because $B^s p^{1-s/2}=o(1)$.

The [direction-height estimate](projective-tail.md) identifies which characteristic-zero contacts this controls. In a frequency box of radius $Z$, all but $O_r(Z^{1+r/2}(B^{-(k-1)/r}+Z^{-1/2+1/r}\log(2Z)))$ of the persistent contacts have first-block height at most $B$, where $k=\lfloor(r+1)/2\rfloor$. If the first frequencies are units modulo $p$, such a vector lies in one of the complete orbits just summed. This statement groups full residue orbits, including their frequencies outside that integer box. Generic frequencies and contacts with larger projective height remain.
