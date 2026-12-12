# Shifted binary blocks after a full power basis

Let $`\alpha`$ be a nonzero nontorsion algebraic integer of degree $`d`$. Keep every binary word on $`1,\alpha,\ldots,\alpha^{d-1}`$. Write $`H=\log M(\alpha)`$ and $`h=\log\rho`$, where $`\rho=\max_\sigma|\sigma\alpha|>1`$. All positions in this note refer to ordinary consecutive powers, and an unused position carries the digit zero.

There are two ways to keep the first $`2^d`$ choices while appending an infinite sequence of binary blocks of lengths $`1,2,\ldots`$. For every near-one unit, a single initial gap suffices for a logarithmic alphabet size of at least $`(1/2-o(1))Hj`$ in each block of length $`j`$. If $`h/H\to1`$, individual independent bits attain $`(1-o(1))Hj`$ with only $`o(d)`$ additional positions in the entire sequence. In both statements all finite products are injective. At a single prescribed start, the number of disjoint translates can also be bounded uniformly in terms of the house.

## A block starting at any later exponent

For $`r\ge d`$ and $`1\le\ell\le d`$ let $`L_{r,\ell}`$ be the maximum number of words on $`\alpha^r,\ldots,\alpha^{r+\ell-1}`$ that give pairwise disjoint translates of the first cube. Form the integral $`d\times\ell`$ coefficient matrix $`B`$ of these powers in the first basis. Let $`m`$ be the maximum number of columns with entries in $`E=\{-1,0,1\}`$ and pairwise disjoint coordinate supports. Then
```math
 e^{(\ell-m)/1400}\le L_{r,\ell}\le2^{\ell-m},
 \qquad
 m\le \frac1h\log\!\left(1+(1-e^{-dh})e^{-(r-d)h}\right).             \tag{1}
```

Here is the reduction to the [adjacent-block estimate](how-long-must-the-next-binary-block-be-to-keep-the-first-power-basis.md). In its rank proof an allowed comparison matrix $`F`$ has at most one entry, equal to $`\pm1`$, per row. A class with common Laurent polynomial $`f(T)=\sum_j F_{ji}T^{j-i}`$ and $`B_i\ne F_i`$ gives independent residuals $`\alpha^i(\alpha^r-f(\alpha))`$. Its size is at most $`\mathop{\mathrm{rank}}(B-F)`$. The coefficient shift $`A`$ satisfies $`A^sB_i=B_{i+s}`$ wherever the two column indices occur. The pair count in the adjacent-block proof therefore gives $`k:=\min_F\mathop{\mathrm{rank}}(B-F)>(\ell-m)/8`$ if $`m<\ell`$, at every $`r`$. The rectangular probability estimate also permits any integer translate $`z`$. For independent uniform binary words $`Y,Y'`$ it gives
```math
 \sup_{z\in\mathbb Z^d}\Pr\{B(Y-Y')\in z+E^d\}\le e^{-k/175}.       \tag{2}
```
Indeed the double-pivot bound only counts the $`3^s`$ target residues on its $`s`$ rows. In the other bound replace each fixed offset modulo five by that offset minus $`z_i`$. Each admissible residue still gives a unique target in $`z_i+E`$, and the same affine pivot equations apply. At $`z=0`$ the independent-set argument gives the lower bound in (1). Fixing all bits outside the chosen $`m`$ columns gives its upper bound.

Evaluate those columns at a conjugate of modulus $`\rho`$. Each uses distinct members of the budget $`1,\rho,\ldots,\rho^{d-1}`$. If their indices are $`J`$, then
```math
 \rho^r\frac{\rho^m-1}{\rho-1}
       \le\sum_{i\in J}\rho^{r+i}\le\sum_{v=0}^{d-1}\rho^v.
```
This is the second bound in (1). In particular $`\ell\ge 2\log(2)/h`$ gives $`L_{r,\ell}\ge e^{\ell/2800}`$ for every start. Once $`\rho^r>\sum_{v<d}\rho^v`$, there is no signed column and $`L_{r,\ell}\ge e^{\ell/1400}`$ for every $`\ell\le d`$.

There is another bound for units at starts of size comparable to the degree. Set $`R=(r+\ell-1)/d`$. Each of the $`m`$ columns gives a signed relation with width between $`d`$ and $`Rd`$. When $`HR^2\log^2(2R)`$ is less than a sufficiently small absolute constant, the bounded-relative-width arity inequality forces each relation to have at least $`c/(RH)`$ terms. Apart from its leading term the relation uses only early sites, so disjointness gives $`m\le C dRH`$. One can take the minimum of this estimate and (1). [Arity bound for signed relations](how-many-signs-a-relation-of-bounded-relative-width-must-use.md)

## One gap separates every later word from the first cube

Suppose $`\alpha`$ is a unit. If
```math
 r>2(d-1)+\frac{2d}{H}\log\!\bigl(d(1+2/H)\bigr),                  \tag{3}
```
then addition is injective on the product of the first cube and the set of **distinct values** of all finite binary words on exponents at least $`r`$. This allows one to use any independently constructed injective alphabets in the later positions.

A collision between different early values would give $`0\ne D=\sum_{i<d} e_i\alpha^i=\alpha^r W`$ with $`e_i\in E`$ and $`W`$ a finite signed word. Put $`u_\sigma=-\log|\sigma\alpha|`$ at the contracting embeddings, counted separately at each complex embedding. Since the absolute norm of a unit is one, the $`u_\sigma`$ sum to $`H`$. Those at least $`H/(2d)`$ have total at least $`H/2`$. At each of them the *tail* bounds $`|\sigma D|\le e^{-ru_\sigma}/(1-e^{-u_\sigma})\le (1+2d/H)e^{-ru_\sigma}`$. At every other embedding the *first cube* bounds $`|\sigma D|\le d\max(1,|\sigma\alpha|)^{d-1}`$. Thus
```math
 1\le |N(D)|\le [d(1+2/H)]^d \exp\!\big((d-1)H-rH/2\big),
```
contrary to (3). Equal early values force equal tail values. For a nonunit algebraic integer, two distinct binary words never have the same value after padding with zeros. A nontrivial collision would give a monic signed relation with constant term $`\pm1`$ after removal of the common initial power, forcing its root to be a unit.

After this gap use the [ordinary block construction for all signatures](independent-alphabets-in-consecutive-binary-blocks.md#a-uniform-factor-in-every-block-at-high-degree). It provides one sequence of consecutive length-$`j`$ alphabets with $`\log |B_j|\ge cj`$ for every $`j`$, where
```math
 c\ge I(H)/2-O((dI(H))^{-1/2}),\qquad
 I(H)=v\,\mathop{\mathrm{arctanh}}(v)-H,\quad v=\sqrt{1-e^{-2H}} .
```
The absolute bound holds for sufficiently large degree and gives $`c\ge(1/2-o(1))H`$ whenever $`H\to0`$. Each stopping time $`t`$ gives at least $`2^d\exp(ct(t+1)/2)`$ sums in $`r+t(t+1)/2`$ positions. Taking the first integer satisfying (3), this is $`O(d+t^2)`$ once $`t^2\ge d\log(2d)/H`$ along the near-one sequence, since Dobrowolski's estimate gives $`H\gg(\log(2d))^{-3}`$. The same gap works beyond every such horizon. [Dobrowolski's degree bound](https://doi.org/10.4064/aa-34-4-391-401)

## Independent bit positions from one expanding conjugate

The following construction uses only one conjugate of maximal modulus and gives a smaller gap when it accounts for most of $`H`$. Set
```math
 q=\left\lceil\frac{\log2}{h}\right\rceil,\qquad
 r=d+1+\left\lceil\frac{\log^+(1/(\rho-1))}{h}\right\rceil .
```
All $`d`$ first sites together with all sites $`r+qv`$ for $`v\ge0`$ are binary dissociated. Indeed $`\rho^r>\sum_{i<d}\rho^i`$ and $`\rho^q\ge2`$. At a highest differing late site $`r+qm`$ the sum of the moduli of every possible earlier difference is at most
```math
 \sum_{i\lt d}\rho^i+\rho^r\sum_{v\lt m}\rho^{qv}\lt\rho^{r+qm}.
```
This strict inequality includes $`m=0`$ and $`\rho^q=2`$. A difference entirely in the first $`d`$ positions cannot vanish by linear independence.

For $`0<\eta<1`$ take $`J=\lceil q/\eta\rceil`$. Before each block $`j<J`$ advance by at most $`q-1`$ unused sites to the next progression site. The ensuing interval of exactly $`j`$ positions has $`\lceil j/q\rceil`$ available bits. From block $`J`$ onward concatenate the intervals with no gaps. Each now has at least $`\lfloor j/q\rfloor\ge(1-\eta)j/q`$ available bits. Letting each available bit vary freely gives logarithmic alphabet size at least
```math
            cj,\qquad c=(1-\eta)\log(2)/q.                              \qquad (4)
```
in every block, with every first-cube choice retained. At all stopping times the number of unused positions outside the chosen intervals and first cube is at most $`r-d+(q-1)(J-1)=O(q\log(2q)+q^2/\eta)`$.

If $`q=o(\sqrt d)`$, taking $`\eta=q/\sqrt d`$ makes this overhead $`o(d)`$ uniformly over *all* stopping times. In particular, along units with $`H\to0`$ and $`h/H\to1`$, Dobrowolski gives $`q=O((\log(2d))^3)`$. Then $`c/H\to1`$ and the total width is at most $`d+t(t+1)/2+o(d)`$ for every $`t`$. This includes hypothetical near-one Salem numbers. It retains the entire initial basis in addition to selecting individual sites in the late blocks. [Earlier dissociated choice in ordinary blocks](independent-alphabets-in-consecutive-binary-blocks.md#a-dissociated-set-meeting-every-block-at-nearly-the-salem-rate)

For a prescribed sequence of adjacent blocks without alignment gaps, a packing in the complex plane gives at least $`\rho^j/12`$ word choices in each block when $`1<\rho\le2`$. This uses the separation of whole words at one conjugate. [House-rate alphabets for prescribed blocks](infinitely-many-independent-binary-blocks-after-a-full-power-basis.md#full-house-rate-from-one-embedding)

For a fixed source, the usual embedding count gives $`|S_N(\alpha)|\le C_\alpha(2N)^d e^{(N-1)H}`$. Indeed each embedding coordinate is at most $`N\max(1,|\sigma\alpha|)^{N-1}`$ in modulus, and the order embeds as a fixed full-rank lattice. Consequently $`c\le H`$ for any infinite sequence of these length-$`j`$ blocks with a bounded total number of unused positions outside the blocks. This is why the rate in (4) is first-order sharp for the stated sequences. At a finite stopping width $`W`$ all the native products transfer to any degree-one prime reduction whenever $`p>W^d e^{(W-1)H}`$, by taking the norm of each nonzero signed difference in that width.

## Which uniform finite horizons would imply the Mahler gap?

Prescribe any function $`F(d)\to\infty`$. If Lehmer's conjecture fails, there are units $`\beta_i`$ of increasing degrees $`d_i`$ and logarithmic Mahler measures $`H_i\to0`$ with
```math
 \log|S_N(\beta_i)|\le (1+1/i)NH_i
 \qquad\text{for every integer }N\ge d_i F(d_i).                      \tag{5}
```
In particular, any universal positive absolute rate of late choices at those horizons would prove the gap, even if the early cube could be discarded. For length-$`j`$ blocks with total contributing length $`t(t+1)/2`$, the same conclusion holds when the total width $`N`$ is at least $`dF(d)`$ and at most a fixed multiple of that contributing length.

Take nontorsion units $`\gamma_i`$ with $`H_i=\log M(\gamma_i)\to0`$. Fix one such unit of degree $`d_0`$. For each sufficiently large prime $`b`$ the polynomial $`T^b-\gamma_i`$ is irreducible over $`K=\mathbb Q(\gamma_i)`$. Indeed, the product $`v`$ of the roots of any monic proper factor of degree $`s`$ gives $`v\in K`$ with $`v^b=\gamma_i^s`$. Since $`(s,b)=1`$, this would make $`\gamma_i`$ a $`b`$th power in $`K`$. Its $`b`$th roots would have degree at most $`d_0`$ and absolute logarithmic height $`h_{\mathrm W}(\gamma_i)/b`$. Northcott finiteness excludes this for all sufficiently large $`b`$.

Choose $`\beta_i^b=\gamma_i`$. All $`b`$ possible roots over each conjugate of $`\gamma_i`$ occur, so $`d_i=bd_0`$ and $`\log M(\beta_i)=H_i`$. The independence of $`1,\ldots,\beta_i^{b-1}`$ over $`K`$ gives the exact product
```math
 |S_N(\beta_i)|=\prod_{u=0}^{b-1}|S_{m_u}(\gamma_i)|,\qquad
 m_u=\#\{0\le j\lt N:j\equiv u\bmod b\}.
```
For the *fixed* source $`\gamma_i`$ the embedding upper bound above gives $`\log|S_m(\gamma_i)|\le(1+1/i)mH_i`$ for all $`m`$ larger than some $`m_i`$. Take $`b`$ so large that $`d_i>d_{i-1}`$ and $`d_0F(bd_0)>m_i+2`$. At every width in (5) each $`m_u\ge\lfloor N/b\rfloor>m_i`$, and their sum is $`N`$. This proves (5). The function $`F`$ is fixed before selecting the sources.

The same proof gives an unconditional identity for the scalar support. Write $`h_{\mathrm{bin}}(\gamma)=\inf_n n^{-1}\log|S_n(\gamma)|`$ and $`h_*=\inf_\gamma h_{\mathrm{bin}}(\gamma)`$ over nontorsion units. Then for every $`F(d)\to\infty`$,
```math
 \liminf_{d\to\infty}\ \inf_{\deg\beta=d}\;
 \sup_{N\ge dF(d)}\,\frac{\log|S_N(\beta)|}{N}=h_* ,
```
where the inner infimum is again over nontorsion units. Every finite-width rate is at least $`h_*`$. Conversely, for a fixed $`\gamma`$ its rates converge to $`h_{\mathrm{bin}}(\gamma)`$ by subadditivity. The radical argument therefore gives, for arbitrarily large $`d=b\deg\gamma`$, one source of degree $`d`$ with *every* rate in the supremum at most $`h_{\mathrm{bin}}(\gamma)+\epsilon`$. Take the infimum over $`\gamma`$ and let $`\epsilon\downarrow0`$.
