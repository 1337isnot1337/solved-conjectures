# Forward affine traps inside short arithmetic progressions

On $`\mathbb F_p`$ take the two arrows $`z\mapsto xz+b`$ for $`b=0,1`$, with digit-one probability $`q\in(0,1)`$. Write $`P_A`$ for the transition matrix killed on leaving a nonempty vertex set $`A`$, and put $`a=\max(q,1-q)`$. Suppose $`A`$ is contained in
```math
        g_0+\Big\{\sum_{i=1}^d w_i g_i:0\le w_i\lt N_i\Big\},\qquad
        V=\prod_{i=1}^d N_i,\qquad C_d=2^d(d+2)! .
```
The coordinate representation may have repetitions. For $`d\ge1`$, there is a gap at every prime in the following range:
```math
       (C_dV)^{2d}\lt p,\quad \varphi(\mathop{\mathrm{ord}}_p x)>d
       \quad\Longrightarrow\quad r(P_A)\le a^{1/(4d)}.                     \tag{1}
```
For an ordinary arithmetic progression of length $`K`$, the stronger conclusion is
```math
       2(K-1)^2\lt p,\quad x\notin\{0,1,-1\}
       \quad\Longrightarrow\quad r(P_A)\le a.                             \tag{2}
```
A singleton fixed point of the more probable arrow attains (2). The square-root scale in its hypothesis is sharp even at multipliers of order greater than $`\sqrt p`$.

## A rational slope in a short interval

Use the integer coordinates $`y\in[0,K-1]`$ of the progression. A zero step or $`K=1`$ gives a singleton directly. For a nonzero step, the two arrows in these coordinates have residues $`xy+t_0`$ and $`xy+t_1`$ with $`t_0\ne t_1`$. If there are at least three internal arrows, two have the same label. Their starting and ending coordinates give nonzero differences $`v,u`$ with magnitudes at most $`K-1`$ and $`xv=u\bmod p`$. For each digit $`b`$, the integer $`vy'-uy`$ on its internal arrows has a fixed residue. The entire range of this integer on the square has width $`(|u|+|v|)(K-1)\lt p`$, so its value is a single integer $`c_b`$. If both labels occur, $`c_0\ne c_1`$ since their residues differ by $`v(t_0-t_1)`$.

Thus all internal arrows follow the rational maps $`y\mapsto (u/v)y+c_b/v`$. The slope $`u/v`$ is nonzero and different from $`\pm1`$. Distinct words of the same length have distinct translation parts when both labels are present: their difference is a nonzero constant times a signed polynomial at $`u/v`$, and trimming that polynomial gives leading and constant coefficients $`\pm1`$. Its only possible rational roots are $`\pm1`$. Hence from a fixed start there are at most $`|A|`$ surviving words at every length. In particular no strongly connected component can branch: two internal arrows from one vertex would give two cycles beginning with different digits, whose concatenations in the two orders give distinct equal-length words with the same endpoint. Each cyclic component is therefore a directed cycle, of radius at most $`a`$. The same cycle conclusion holds when only one label occurs or there are at most two arrows, since the two images of one source differ. This proves (2).

For sharpness take a reduction $`x`$ of the golden ratio, so $`x^2=x+1`$. The words $`100`$ and $`011`$ in chronological order are length-three loops based at $`-x/2`$. Twice their joint vertex set is $`\{-x,1-x,-1,-1-x,1-2x\}`$. Their arbitrary concatenations give fair radius at least $`2^{-2/3}>1/2`$. Put $`m=\lceil\sqrt p\rceil`$. Among $`0,x,\ldots,mx`$ two residues lie in the same one of $`m`$ consecutive intervals of length at most $`m`$. Hence some $`1\le h\le m`$ has $`hx`$ represented by an integer of magnitude at most $`m`$. Multiplying the five doubled vertices by $`h`$ places them in an interval of length at most $`4m+1`$, since the coefficients of $`1,x`$ each have range two. Undoing the scaling puts the actual trap in a single dilated progression of that length. The golden ratio has a reduction of order greater than $`\sqrt p`$ on a positive proportion of every sufficiently large dyadic interval of primes. [High-order reductions of a fixed unit](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)

## Lifting the edge equations in bounded rank

Choose one coordinate vector $`w_z`$ for each $`z\in A`$. For every internal arrow $`z\mapsto z'`$ of digit $`b`$ form a polynomial row
```math
                  [\,T w_z-w_{z'}\mid 1\mid b\,].                           \tag{3}
```
At $`T=x`$ the first $`d+1`$ columns and the augmented matrix have the same rank $`h`$: the physical coordinates solve $`(xw_z-w_{z'})\cdot g+(x-1)g_0=-b`$. There is nothing to prove with no arrows. Otherwise choose an $`h`$-minor $`M`$ of the first columns nonzero at $`x`$. All $`(h+1)`$-minors of the augmented matrix vanish at $`x`$. Each minor of either matrix has degree at most $`d`$ and coefficient one-norm at most $`C_dV`$. Indeed each nonconstant column contributes at most $`2N_i`$ to each product in the determinant expansion, and there are at most $`(d+2)!`$ products.

If every augmented minor of size $`h+1`$ is identically zero, take any integer $`\alpha>2`$ with $`M(\alpha)\ne0`$. Both matrices still have the same rank. Otherwise collect the nonzero minors of that size, let $`D\le d`$ be their largest degree, and let $`G`$ be their primitive rational gcd. Since a nonzero constant of magnitude at most $`C_dV`$ cannot vanish at $`x`$, one has $`D\ge1`$. We claim $`G(x)=0\bmod p`$. All shifts of the minors of degree below $`2D`$ span over $`\mathbb Q`$ the whole space of multiples of $`G`$ in that degree range. To see this, take a size-$`h+1`$ minor $`F`$ of degree $`D`$. Modulo $`F`$ the minors generate the image of $`(G)`$, using multipliers of degree below $`D`$. Subtract their shifted combinations and restore multiples of $`F`$ to obtain the claimed span. The corresponding integer matrix thus has rank $`2D-\deg G`$. An integer minor witnessing this rank has magnitude at most $`(C_dV)^{2D}\lt p`$ by the row norms and Hadamard. The leading coefficient of $`G`$ divides that of $`F`$ and survives modulo $`p`$. If $`G(x)\ne0`$, all shifted rows would be divisible by $`(T-x)G`$ modulo $`p`$ by Gauss's lemma, contradicting the preserved rank. [Shifted-minor argument](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#one-factor-preserves-all-the-short-periodic-points)

Choose a primitive irreducible factor $`P`$ of $`G`$ vanishing at $`x`$ modulo $`p`$, and any complex root $`\alpha`$. It is nonzero, and a cyclotomic factor $`\Phi_j`$ would give $`\mathop{\mathrm{ord}}_p x\mid j`$ and $`\deg P=\varphi(j)\ge\varphi(\mathop{\mathrm{ord}}_p x)>d`$, impossible. The minor $`M(\alpha)`$ is nonzero, since otherwise $`P`$ divides $`M`$ integrally and $`M(x)=0`$. All the size-$`h+1`$ augmented minors vanish at $`\alpha`$, so the two ranks again agree.

In either case one can solve (3) at $`\alpha`$ with the last column coefficient fixed at one. If $`y_z`$ is the resulting linear form in $`w_z`$, the equations read $`y_{z'}=\alpha y_z+c+b`$ with one common $`c`$. Adding $`c/(\alpha-1)`$ to all the $`y_z`$ removes $`c`$. Every surviving path is consequently sent to a native path with the same digit string, ending in a set of size at most $`|A|`$. For any number $`m`$ of steps, each row sum of $`P_A^m`$ is at most $`|A|`$ times the largest native endpoint probability at width $`m`$. [Endpoint bound for a killed walk](closed-binary-walks-and-the-spectral-radius-on-small-sets.md#the-forward-walk-killed-on-leaving-a-set)

If $`\alpha`$ is not an algebraic unit, signed-polynomial trimming as in the interval proof gives at most one word per native endpoint, with mass at most $`a^m`$. Otherwise its degree is at most $`d`$. Dimitrov's theorem applied to the reversed minimal polynomial gives a conjugate of $`\alpha`$ of modulus at least $`2^{1/(4d)}`$. Along the sites $`0,4d,8d,\ldots<m`$ all binary sums are distinct, by leading-term dominance at this conjugate. Conditioning on the other bits bounds every native atom by $`a^{\lceil m/(4d)\rceil}`$. Taking $`m`$-th roots of the row bounds proves (1). [Dimitrov, The Schinzel–Zassenhaus conjecture](https://annals.math.princeton.edu/articles/22975)

## Preserving pair sums and every induced arrow

Under the same size and order hypotheses as (1), the model can preserve every vertex, every labeled edge and every equality of two pair sums in both directions. To (3) append a row $`[w_u+w_v-w_y-w_z\mid0\mid0]`$ for each $`u+v=y+z`$ in $`A`$, allowing repetitions. Its entries in column $`i`$ have magnitude at most $`2N_i`$, so all bounds on minor degrees and coefficient norms still hold. Use these enlarged matrices to define $`h,M,G`$ as above. The empty minor is one if the rank is zero. At a marked root $`\alpha`$ their ranks are both $`h`$.

For each pair of unequal vertices append its coordinate difference as a prospective row with two final zeros. Do the same for every unequal pair sum and, using (3), for every missing labeled arrow between two vertices. Test these rows one at a time. Each increases the augmented rank at $`x`$, since the physical homogeneous solution $`(g_1,\ldots,g_d,(x-1)g_0,1)`$ vanishes on the old rows and is nonzero on the proposed row. The resulting $`(h+1)`$-minor nonzero at $`x`$ remains nonzero at any root of the marked factor. In the generic case, choose the integer $`\alpha>2`$ to avoid the roots of $`M`$ and of all these finitely many nonzero minors.

Over $`\mathbb Q(\alpha)`$ the old equations have a solution with final coordinate one. Their entire homogeneous kernel is spanned by solutions with that coordinate one: each zero-last-coordinate solution is a difference of two such solutions. Thus each forbidden row cuts out a proper affine subset of the normalized solution space. This space over an infinite field has a point avoiding their finite union. Its translated coordinates give a bijection from $`A`$ to a native set that preserves the induced labeled graph and is a Freiman isomorphism of order two. In particular, if any strongly connected component branches then the source is a marked nontorsion algebraic unit of degree at most $`d`$: two cycles with different first digits give a nonzero signed word collision by concatenating them in the two orders.

## Bounded doubling at polynomial size

For any fixed $`K_0\ge1`$ take $`d_0=\max(1,\lceil d(K_0)\rceil)`$, where Green and Ruzsa enclose each set with $`|A+A|\le K_0|A|`$ in a proper coset progression of rank at most $`d(K_0)`$ and cardinality at most $`f(K_0)|A|`$. In $`\mathbb F_p`$ its subgroup is trivial whenever this bound is below $`p`$. Its properness identifies its volume with its cardinality. Taking $`\eta=1/(4d_0)`$ ensures $`(C_{d_0}f(K_0)p^\eta)^{2d_0}\lt p`$ at all sufficiently large primes. Padding with sides of length one in (1) therefore proves
```math
  |A|\le p^\eta,\quad |A+A|\le K_0|A|,\quad
  \varphi(\mathop{\mathrm{ord}}_p x)>d_0
        \quad\Longrightarrow\quad r(P_A)\le a^{1/(4d_0)}.                 \tag{4}
```
In particular, at high-order marks, any sequence of traps of size $`p^{o(1)}`$ and radius tending to one must have $`|A+A|/|A|\to\infty`$. The exponents in (4) depend only on the doubling bound and the gap also depends on the fixed digit bias. [Green–Ruzsa, Theorem 1.1](https://arxiv.org/pdf/math/0505198#page=2)
