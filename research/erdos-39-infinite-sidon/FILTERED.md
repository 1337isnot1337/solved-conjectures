# A dimension obstruction for nested quadratic Sidon graphs

This is a restriction on a construction for [Erdős 39 and 1191](README.md). It gives no upper bound for arbitrary integer Sidon sets.

## The flag inequality

Let $`V_1\subset\cdots\subset V_N`$ have dimensions $`1,\ldots,N`$ over any field. Let $`B:V_N\times V_N\to W`$ be bilinear with $`B(x,y)\ne0`$ whenever both inputs are nonzero. Symmetry and associativity are unnecessary. Put

```math
 W_m=\mathop{\mathrm{span}}\{B(x,y):x,y\in V_m\},\qquad w_m=\dim W_m.
```

For every $`m`$ with $`w_m\lt N`$,

```math
 \boxed{\displaystyle
 m\le\sum_{j=m+1}^{w_m+1}(w_j-w_m).}
```

In particular, a tight prefix $`w_m=m`$ followed by any further input forces $`w_{m+1}\ge 2m`$.

**Proof.** Multiplication by any nonzero vector of $`V_m`$ is injective, so $`w_m\ge m`$. Choose an adapted basis $`e_1,\ldots,e_N`$. The linear map

```math
 V_m\longrightarrow\bigoplus_{j=m+1}^{w_m+1} W_j/W_m,\qquad
 h\longmapsto \big(B(h,e_j)+W_m\big)_j
```

is injective. Otherwise a nonzero vector in its kernel multiplies all of $`V_{w_m+1}`$ into $`W_m`$, an injection from dimension $`w_m+1`$ into dimension $`w_m`$. Comparing dimensions proves the claim.

The same proof permits any nested spaces containing the indicated images. In particular, suppose $`w_j\le j+S`$ for every $`j\le N`$, with $`S`$ a nonnegative integer. Enlarge the flag to dimensions $`j+S`$ by adding auxiliary ambient coordinates if necessary, then choosing spaces backwards from $`N`$. Each enlarged space already contains the next smaller original one. Taking $`m=N-S-1`$ if positive gives

```math
 N-S-1\le\sum_{i=1}^{S+1}i=\frac{(S+1)(S+2)}2,
 \qquad
 S\ge\frac{\sqrt{8N+9}-5}{2}.
```

When $`N-S-1\le0`$ the same numerical inequality holds directly. Thus even a construction allowed to depend on its terminal dimension cannot keep a logarithmic excess at all intermediate dimensions.

## Why this applies to the graph

Suppose the field is finite of odd characteristic and $`Q`$ is a quadratic map with bilinear polar form $`B(h,x)=Q(x+h)-Q(x)-Q(h)`$. For fixed $`h\ne0`$, the second coordinate of a difference with first coordinate $`h`$ is $`Q(h)+B(h,x)`$. The graph on the whole input space is Sidon precisely when this is injective in $`x`$ for every such $`h`$. The span of the quadratic values on each prefix is exactly $`W_m`$, by polarization and $`2Q(x)=B(x,x)`$.

Consequently at some prefix $`m\le N`$ the graph of size $`q^m`$ over a field of order $`q`$ sits in a product of input and output spans of dimension at least

```math
 2m+\frac{\sqrt{8N+9}-5}{2}.
```

Measured against the square root of the size of that product, the ratio is at most $`q^{-(\sqrt{8N+9}-5)/4}`$. This excludes an all-prefix polylogarithmic loss in the product model. It does **not** exclude losses of the form $`q^{o(m)}`$ or nonquadratic graphs. The product size is not a lower bound for every conceivable encoding of a sparse set into integers.

## Rank interpretation

For any $`r`$ with $`w_m-m\lt r\le N-m`$, project multiplication by $`h\in V_m`$ to a map from $`V_{m+r}/V_m`$ into $`W_{m+r}/W_m`$. For $`h\ne0`$ the kernel has dimension at most $`w_m-m`$, since its preimage injects into $`W_m`$. The resulting matrices form a linear rank-metric code whose successive column heights are bounded by $`w_{m+i}-w_m`$. The displayed inequality uses the shortest nontrivial window. It is the elementary column-counting case of the [Ferrers diagram Singleton bound](https://arxiv.org/abs/1506.05558). The extra requirement here is simultaneous realization along one flag by a single multiplication.
