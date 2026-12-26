# Binary coverage on finite quotients and periodic points of a Salem order

Let $`1\lt\lambda\lt 2^{1/4}`$ be a fixed Salem number of degree $`d`$, let $`O=\mathbb Z[\lambda]`$, $`H=\ln\lambda`$ and $`u=d-2`$. For any ideal $`I`$ of finite index $`q\ge2`$, write $`x=\lambda\bmod I`$. The least $`n`$ for which the binary words $`S_n(x)=\{\sum_{i=0}^{n-1} b_i x^i:b_i\in\{0,1\}\}`$ fill $`O/I`$ is

```math
 N(I)=\frac{\ln q-u\ln\ln q}{H}+O_\lambda(1).                          \tag{1}
```

The additive error is independent of the ideal, the number of residue characteristics and the exponents of prime powers in the index. In particular, at any list of distinct degree-one reduction ideals the same word can prescribe an arbitrary residue at every listed root. Distinct maximal ideals are comaximal, so the index in (1) is the product of their residue-field sizes. The result includes all quotients $`O/mO`$ of size $`m^d`$.

## Passing to an arbitrary ideal

First take a Salem number $`1\lt\beta\lt\sqrt2`$, a finite-index ideal $`J`$ of $`O'=\mathbb Z[\beta]`$ and $`q'=|O'/J|`$. The finite-correction theorem extends to this quotient. In its scaled embedding box of original volume $`V\asymp_\beta\beta^m m^u`$, the ideal lattice has covolume $`C_\beta q'/V`$. For every nonzero $`a\in J`$ the integer $`|N(a)|=[O':aO']`$ is a multiple of $`q'`$, since $`aO'\subseteq J`$. The shortest scaled vector therefore has length at least $`c_\beta(q'/V)^{1/d}`$. Minkowski's second theorem bounds the largest successive minimum, and hence the covering radius, by $`C'_\beta(q'/V)^{1/d}`$. For $`V`$ a sufficiently large multiple of $`q'`$, every coset meets the native target box. The archimedean approximation there gives a single finite error set $`E_\beta\subset O'`$ independent of $`J`$ and $`m`$. Thus $`S_m(\beta\bmod J)+E_\beta\bmod J`$ fills the quotient. [Target box and archimedean approximation](many-distinct-binary-sums-at-every-prime-reduction-of-a-salem-number-below-the-square-root-of-two.md#the-native-box-and-the-finite-error-set).

Multiplication by $`\beta`$ is invertible in every quotient since $`\beta`$ is a unit of the order. The translation estimate therefore applies in the additive group of $`O'/J`$, with the same fixed integer $`K`$. For each fixed $`\delta>0`$, all but at most $`\delta q'`$ elements occur by a width $`m=(\ln q'-u\ln\ln q')/\ln\beta+O_{\beta,\delta}(1)`$ for $`q'\ge2`$. [Translation estimate](the-first-complete-binary-window-at-the-reductions-of-a-small-salem-number.md#amplifying-a-fixed-set-of-corrections).

Now take $`\beta=\lambda^2`$. It has degree $`d`$, since equality of the squares of distinct conjugates would send another conjugate to $`-\lambda`$ under an automorphism taking the first to $`\lambda`$. Put $`D=[O:O']`$, which is finite by equality of degrees. In $`G=O/I`$ write $`B`$ for the image of $`O'`$, so $`|B|=q'`$ for $`J=I\cap O'`$ and $`q/D\le q'\le q`$. Even and odd powers give $`G=B+xB`$. For every $`g\in G`$ the number of pairs in $`B\times xB`$ summing to $`g`$ is

```math
 |B\cap xB|=\frac{(q')^2}{q}\ge \frac{q'}{D}.
```

Choose $`\delta=1/(4D)`$. At most $`2\delta q'`$ pairs for a given $`g`$ can be lost to the omissions in the two copies of the binary support, since either entry determines the other. Thus $`S_{2m}(x)=G`$. As $`\ln\beta=2H`$ and $`q/D\le q'\le q`$, this proves the upper bound of (1). There are only finitely many sublattices of bounded index. All their covering widths are finite, since arbitrarily distant powers repeat in each finite unit group and the powers span the quotient additively. This includes $`q'=1`$. Finally, the native upper bound $`|S_n(\lambda)|\ll_\lambda\lambda^n n^u`$ gives the matching lower bound in (1).

## Words on a periodic orbit

For each positive integer $`k`$ take $`I_k=(\lambda^k-1)O`$, so the positions in a word repeat modulo $`k`$. Write $`N_k=N(I_k)`$ and set $`N_k=0`$ if the quotient is trivial. Its order is

```math
 q_k=(\lambda^k-1)(1-\lambda^{-k})
       \prod_{j=1}^{u/2}|1-z_j^k|^2,
```
where $`z_j`$ denotes one member of each pair of unit-circle conjugates. This finite group is also the character group of the fixed points of the $`k`$th power of the torus automorphism dual to multiplication by $`\lambda`$ on $`O`$. Indeed a fixed character of $`O`$ vanishes on $`I_k`$.

Since $`q_k\ll_\lambda e^{kH}`$, (1) implies for every sufficiently large $`k`$
```math
 N_k\ \le\ k-\frac{u}{H}\ln k+O_\lambda(1).                            \tag{2}
```
Here $`v-u\ln v`$ increases for $`v>u`$, and the bounded indices can be treated directly. On a set of positive natural density of integers $`k`$ all $`|1-z_j^k|`$ exceed one. The joint angles are rationally independent with one, so this follows by equidistribution on a torus and the zero measure of the boundary of that region. Then $`q_k\asymp_\lambda e^{kH}`$ and (2) holds with equality up to bounded error. [Independence of the Salem angles](many-distinct-binary-sums-at-every-prime-reduction-of-a-salem-number-below-the-square-root-of-two.md#a-finite-pattern-in-the-compact-coordinates).

There are also infinitely many $`k`$ at which a longer interval of consecutive positions can be left unused. For $`s=u/2`$, simultaneous Dirichlet approximation gives unbounded $`k`$ with $`|1-z_j^k|\le 2\pi k^{-1/s}`$ for every $`j`$. Indeed a grid of $`L^s`$ boxes in the angle torus gives a difference $`1\le k\le L^s`$ with each distance to an integer at most $`1/L`$. The resulting $`k`$ are unbounded by irrationality. At these times the product in $`q_k`$ is $`O_\lambda(k^{-2})`$. Substitution into (1), using the same monotonicity, gives

```math
 N_k\ \le\ k-\frac{u+2}{H}\ln k+O_\lambda(1).                          \tag{3}
```

For Lehmer's Salem number, ordinary binary words can therefore prescribe every periodic residue while leaving at least $`8\ln k/\ln\lambda-O_\lambda(1)`$ consecutive positions unused for all large periods, and at least $`10\ln k/\ln\lambda-O_\lambda(1)`$ infinitely often. All constants in these estimates are for one fixed Salem order.

## Frequency of the additional saving

Let $`D_k=k-(u/H)\ln k-N_k`$ and $`s=u/2`$. The lower and upper natural densities of $`\{k:D_k\ge T\}`$ are both comparable to
```math
                       e^{-HT/2}\,T^{s-1}                               \tag{4}
```
for every sufficiently large fixed $`T`$, with constants depending only on $`\lambda`$.

Write $`W_k=\prod_j|1-z_j^k|^2`$. If $`\ln q_k\ge kH/2`$, (1) gives $`D_k=-H^{-1}\ln W_k+O_\lambda(1)`$ since $`q_k=e^{kH}(1-\lambda^{-k})^2 W_k`$ and $`\ln\ln q_k=\ln k+O_\lambda(1)`$. At the remaining large $`k`$ we have $`N_k\le k/2+O_\lambda(1)`$ and $`W_k\ll_\lambda e^{-kH/2}`$, including trivial quotients. Hence up to finitely many periods for each fixed $`T`$, the event contains $`W_k\le c_\lambda e^{-HT}`$ and is contained in $`W_k\le C_\lambda e^{-HT}`$.

Equidistribution gives the densities of the bounding events as their Haar volumes. The level sets at positive thresholds have measure zero by conditioning on all but one angle. For independent uniform angles $`t_j`$ modulo one, $`|1-e^{2\pi i t_j}|\asymp\|t_j\|`$, where $`\|\cdot\|`$ is distance to the nearest integer. Each $`2\|t_j\|`$ is uniform on the unit interval. For independent uniform variables $`U_j`$ on that interval and $`0\lt a\le1`$,
```math
 \Pr\left\{\prod_{j=1}^s U_j\le a\right\}
       =a\sum_{i=0}^{s-1}\frac{(\ln(1/a))^i}{i!},
```
by integrating the density of the sum of the $`s`$ independent mean-one exponential variables $`-\ln U_j`$. The Haar volume at threshold $`W\le\epsilon`$ is therefore comparable to $`\sqrt\epsilon(\ln(1/\epsilon))^{s-1}`$ as $`\epsilon\downarrow0`$. Substitution proves (4).
