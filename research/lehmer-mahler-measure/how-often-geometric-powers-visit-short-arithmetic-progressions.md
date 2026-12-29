# How often geometric powers visit short arithmetic progressions

Let $`p\ge5`$ be prime and $`1\le n\le\mathop{\mathrm{ord}}_p(x)`$ for $`x\in\mathbb F_p^\times`$. For an integer $`K\ge1`$ put $`B=(1+n/\log p)\log(2K)`$, and let $`[z]_p`$ denote the least absolute residue. Every translated and dilated interval satisfies the uniform estimate

```math
 \#\{0\le i\lt n: |[\xi x^i-c]_p|\le K\}\ll B
 \qquad(\xi\ne0,\ c\in\mathbb F_p).                                    \qquad (1)
```

The implicit constant is absolute. At $`n\asymp\log p`$, every arithmetic progression of length $`K`$ contains at most $`O(\log(2K))`$ powers. This order is attained for $`x=2`$, $`\xi=1`$ and $`n=\lfloor\log_2 p\rfloor`$: the first $`1+\lfloor\log_2 K\rfloor`$ powers are centered hits, up to truncation at $`n`$. The order condition holds because $`2^j-1\lt p`$ for $`j\le n`$.

## Small integer lifts of powers

Let $`I`$ be the centered hit indices in (1), so $`c=0`$. We may assume $`K\lt p/2`$ and $`|I|\ge4`$. Let $`s`$ be the least positive spacing between two indices of $`I`$. The two nonzero lifts at a pair attaining it give a reduced rational $`a/b`$ representing $`x^s`$ modulo $`p`$. Its height $`H=\max(|a|,|b|)`$ lies between $`2`$ and $`K`$. Indeed $`3s\le n-1`$, so $`x^s`$ cannot equal $`1`$ or $`-1`$. If $`s\log K\ge\frac12\log(p/2)`$, spacing alone gives $`|I|\le1+n/s\ll B`$.

Otherwise break the ordered hits into clusters at every gap at least $`T=(\log(p/2)-s\log K)/\log H`$. For consecutive hits at distance $`t\lt T`$, their integer lifts $`z_i,z_{i+t}`$ satisfy

```math
       a^t z_i^s=b^t z_{i+t}^s.
```

The two sides agree modulo $`p`$ and their difference has magnitude at most $`2H^t K^s\lt p`$. Multiplying ratios inside a cluster gives $`(a/b)^{j-i}=(z_j/z_i)^s`$ at its endpoints. The reduced height on the left is $`H^{j-i}`$, while the right has height at most $`K^s`$. The cluster therefore contains at most $`1+\log K/\log H`$ hits by the minimal spacing. There are at most $`1+n/T`$ clusters. Their product is $`O(B)`$ since $`T\ge\log(p/2)/(2\log H)`$ and $`2\le H\le K`$.

## Seven nearby hits determine a center of degree at most two

For the translated case write $`u_i=[\xi x^i-c]_p`$ at each hit. These are distinct integers of absolute value at most $`K`$. Set $`Q=\log p`$. If $`Q\le100\log(6K)`$, the trivial bound $`n`$ suffices. Otherwise partition the index interval into successive windows of length $`L=\lfloor Q/(4\log(6K))\rfloor`$, allowing a shorter last window. If each contains at most six hits, their total is $`O(1+n/L)=O(B)`$.

Suppose one window has at least seven hits. Any three of its hits $`i\lt j\lt k`$ give a nonzero integer trinomial vanishing at $`x`$,

```math
  F(T)=(u_j-u_i)T^{k-i}-(u_k-u_i)T^{j-i}+u_k-u_j .
```

Its degree is at most $`L`$ and its coefficient absolute sum is at most $`6K`$. Choose a primitive irreducible integer factor $`P`$ of one such trinomial with $`P(x)=0\bmod p`$. Such a factor exists since the trinomial has nonzero coefficients modulo $`p`$. Its ordinary Mahler measure obeys $`M(P)\le6K`$ by the unit-circle bound on the trinomial. Every other triple in this window vanishes at the same algebraic root $`\alpha`$ of $`P`$. Indeed a nonzero resultant with its trinomial would be divisible by $`p`$, whereas the product over the roots of $`P`$ bounds its log absolute value by $`\deg(P)\log(6K)+L\log M(P)\lt Q`$.

Fix a place above $`p`$ where $`\alpha`$ reduces to $`x`$. To obtain it, invert the leading coefficient of $`P`$, which has absolute value at most $`M(P)\lt p`$. The root is integral over this localization, and lying over the evaluation ideal $`(\alpha-x,p)`$ gives the place. The identities for triples imply that there are $`b\ne0`$ and $`\gamma`$ in $`\mathbb Q(\alpha)`$ such that $`\alpha^i=b(\gamma+u_i)`$ at every hit in the window. The affine function is determined by any pair of hits. Its slope $`b`$ reduces to $`\xi^{-1}`$ because the offsets are distinct modulo $`p`$, so $`\gamma`$ reduces to $`c`$.

At each embedding with $`z=\sigma\gamma`$, the values $`\log Q_z(u_i)`$, where $`Q_z(u)=|z+u|^2`$ for real $`u`$, are affine in $`i`$. A constant allows at most two distinct offsets. If $`\deg\gamma\ge3`$ or $`\gamma`$ is real quadratic, pick two conjugates $`z,w`$ neither equal nor complex conjugate, extending their embeddings to $`\mathbb Q(\alpha)`$. When both affine functions are nonconstant, eliminating $`i`$ makes $`\log Q_w(u)-v\log Q_z(u)`$ constant at all offsets for some real $`v`$. The numerator of its derivative, $`Q_w'Q_z-vQ_w Q_z'`$, has degree at most three and cannot vanish identically. Its leading term would force $`v=1`$, and then the monic quadratics would coincide. Rolle's theorem on the real line split at their at most two real zeros now gives at most six offsets. Seven hits therefore force $`\gamma`$ to be rational or imaginary quadratic. Write $`d=[\mathbb Q(\gamma):\mathbb Q]\le2`$.

We also need the size of this lift. Write $`h`$ for the absolute logarithmic height, the average over all places of the positive parts of the logs of the absolute values, with the usual local degree weights. Put $`s=k-j`$ for one of the triples above, with trinomial coefficients $`A,D,E`$ in descending order. At every archimedean place with $`|\alpha|>1`$ its equation gives $`|\alpha|^s\le (|D|+|E|)/|A|`$. At any finite place with $`|\alpha|_v>1`$ it gives $`|\alpha|_v^s\le|A|_v^{-1}`$. Summing gives $`h(\alpha^s)\le\log(6K)`$: the archimedean part is at most $`\log(\max(|A|,|D|+|E|)/|A|)`$ and the finite part at most $`\log |A|`$. Now

```math
          \gamma=\frac{u_k-\alpha^s u_j}{\alpha^s-1},
          \qquad h(\gamma)\le h(\alpha^s)+\log(2K+2).
```

The denominator is nonzero since $`x^s\ne1`$. For the height inequality write numerator and denominator as homogeneous linear forms in the coordinates of $`\alpha^s`$. Their local maximum grows by a factor of at most $`2K+2`$ at infinite places and by at most one at finite places.

## Using the same lift on the whole orbit segment

Every hit, including those outside the original window, provides a local unit $`\gamma+u_i`$ at the marked place of $`\mathbb Q(\gamma)`$. For any ratio $`w=(\gamma+u_j)/(\gamma+u_i)`$, the same homogeneous linear-form estimate gives $`d h(w)\le B_1=10\log(6K)`$. If two local units $`v,w`$ reduce to the same residue, either they agree or $`Q\le d(h(v)+h(w)+\log2)`$. Indeed the numerator of their nonzero difference has a factor of norm at least $`p`$, and local triangle inequalities bound its height by $`h(v)+h(w)+\log2`$.

Let $`s`$ now be the least spacing in the whole hit set $`I`$ and choose one pair at that spacing to define $`\rho=(\gamma+u_{i+s})/(\gamma+u_i)`$. Put $`H_0=d h(\rho)\le B_1`$. If $`sB_1\ge Q/4`$, spacing gives $`|I|\le1+4n B_1/Q`$. Otherwise break the ordered hits at gaps of length at least $`Q/(4H_0)`$, taking one cluster if $`H_0=0`$. At a smaller gap $`t`$ the powers $`\rho^t`$ and $`((\gamma+u_{j+t})/(\gamma+u_j))^s`$ agree modulo the marked place. Their total height times $`d`$ is at most $`tH_0+sB_1\lt Q/2`$, so they agree in the number field. This equality telescopes through each cluster. At its endpoints it gives $`tH_0\le s B_1`$ with $`t`$ the total span.

If $`H_0>0`$, then $`H_0\ge\log 2`$. For a rational number this follows from its reduced numerator and denominator. For a nonreal quadratic root of a primitive integer polynomial $`AT^2+DT+E`$, the two conjugates have equal modulus, so $`e^{H_0}=\max(|A|,|E|)`$ is an integer. Thus the number of hits is at most $`(1+4nH_0/Q)(1+B_1/H_0)\ll B`$. If $`H_0=0`$, every conjugate of the nonzero $`\rho`$ has modulus one by the product formula. In the single cluster, the exact identities give constant $`|\gamma+u_i|`$ at any embedding, allowing at most two offsets. This proves (1).

## Cuts concentrated in short progressions

Consider the additive graph with the $`2n`$ signed steps $`\pm x^i`$, each with its own label. Let $`U`$ be a union of $`J`$ arithmetic progressions with arbitrary nonzero steps, starting points, and lengths $`K_1,\ldots,K_J`$. From **every** vertex $`y`$, the number of positive steps ending in $`U`$ is

```math
                  \ll (1+n/\log p)\sum_{j=1}^J\log(2K_j).              \qquad (2)
```

Indeed each target progression becomes a translated interval for the powers after scaling by the inverse of its own step. Negative steps give the same bound. Write $`\Phi(A)`$ for the fraction of labeled steps leaving $`A`$ from a uniform point of $`A`$. If $`A`$ is nonempty and $`|A\setminus U|\le\varepsilon |A|`$, then

```math
           1-\Phi(A)\le\varepsilon+
             O\big((1/n+1/\log p)\sum_{j=1}^J\log(2K_j)\big).          \qquad (3)
```

Each point outside $`U`$ can receive at most $`2n`$ labeled steps from $`A`$. Hence for $`n\asymp\log p`$ and $`\Phi(A)+\varepsilon\le1-\delta`$ with fixed $`\delta>0`$, the total $`\sum_j\log(2K_j)`$ of every such cover is $`\gg_\delta n`$, with the width comparison constants understood. Even a multiplier with small binary support expands almost maximally on each progression of subpower size. [Relation between binary support and conductance on all small sets](which-graph-measures-growth-of-binary-sums-in-a-prime-cycle.md)

When the progressions share a common step $`d`$ and have length at most $`K`$, the centered integer proof alone already gives the necessary bound on $`J`$. For one starting vertex assign each of its $`m`$ positive hits to one containing progression, with counts $`m_1,\ldots,m_J`$. In a pair assigned to the same progression with index gap $`t`$, the residue $`[d^{-1}(x^t-1)x^i]_p`$ has magnitude less than $`K`$. For fixed $`t`$ each starting index counts only once across all progressions, and $`x^t\ne1`$. If $`B_0`$ is the maximum centered count in (1) over all dilations, then $`\sum_j\binom{m_j}{2}\le nB_0`$. Cauchy–Schwarz gives $`m\le J+\sqrt{2JnB_0}`$. Counting incoming steps outside the union as above again forces $`J\gg_\delta n/B`$ for a cut with $`\Phi(A)+\varepsilon\le1-\delta`$.
