# Nonreal traces force linearly many negative moment directions

Consider a nontorsion reciprocal algebraic unit $`x`$ of degree $`2d`$. Assume that no two distinct conjugates have a root of unity as their quotient. Let $`q=p^k>2`$ be a prime power and write $`A=Q_{q/p}`$, $`B=Q_q`$ for the polynomials of the powered inverse-pair traces. If the original trace $`x+x^{-1}`$ has a nonreal conjugate, then the moment construction for totally real traces has **linearly many negative and linearly many positive directions**. This holds even for a single nonreal conjugate pair of traces.

Precisely, at infinity take the real Laurent expansion of
```math
       f(z)=\frac{z-\sqrt{z^2-4}\,(B(z)/A(z))^{2/q}}{2}
                    -\text{its polynomial part}
           =\sum_{j\ge0} s_j z^{-j-1}.
```
Choose the square root asymptotic to $`z`$ and the power asymptotic to one. For $`H_N=(s_{i+j})_{0\le i,j<N}`$, let $`i_+,i_-`$ count its positive and negative eigenvalues. If $`S`$ is the Stahl compact set of this germ and $`\omega_S`$ its logarithmic equilibrium probability measure, then
```math
    \liminf_{N\to\infty}\frac{\min(i_+(H_N),i_-(H_N))}{N}
          \ \ge\ \omega_S(\{\Im z>0\})\ >0 .
```
At fixed $`q`$ and $`M(x)\le B_0`$, the quantity on the right is at least $`c(q,B_0)|\Im\beta|/(d\log(2d))`$ for each nonreal root $`\beta`$ of either trace polynomial and a constant $`c(q,B_0)>0`$. The limit in $`N`$ is taken for a fixed input polynomial. The preceding [positive-measure theorem](a-uniform-mahler-house-gap-at-critical-prime-power-trace-discrepancy.md) applies when every trace is real and the prescribed discrepancy is sufficiently small.

## Fractional powers and nonreal monodromy

The trace values within each $`Q_j`$, $`j\ge1`$, are distinct. Equality of two powered traces would identify the corresponding roots up to inversion after taking the power, contrary to the conjugate hypothesis. The two monic integer polynomials $`A,B`$ have no common zero: equality between the two lists would identify powers of distinct positive absolute heights up to inversion. They also avoid $`\pm2`$, which would signal torsion. If $`y+y^{-1}`$ is nonreal, then $`y`$ is nonreal and $`|y|\ne1`$. No $`y^j`$ is real, since $`y/\bar y`$ would then be torsion. Thus $`y^j+y^{-j}`$ stays nonreal at every positive exponent.

Put $`e=q/\gcd(q,2)>1`$, $`L=\mathbb C(z,\sqrt{z^2-4})`$ and $`v=(B/A)^{1/e}`$. Any simple nonreal zero of $`B`$ has valuation one at both places of $`L`$ above it. Consequently $`L(v)/L`$ is a cyclic extension of degree $`e`$: the polynomial $`X^e-B/A`$ is Eisenstein at that valuation, and all $`e`$th roots of unity are constants. A loop about the zero sends $`v`$ to a primitive $`e`$th root of unity times $`v`$, fixing $`\sqrt{z^2-4}`$. A nonreal zero of $`A`$ gives the inverse generator. Since $`2/\gcd(q,2)`$ is prime to $`e`$, the moment germ above retains full branching there.

More generally any real Laurent germ in $`L(v)`$ outside $`L`$ has nontrivial monodromy at each of these nonreal zeros. Meromorphic single-valued continuation at even one of them would fix that germ under the entire cyclic group and put it in $`L`$. Multiplying $`B/A`$ by rational products of cyclotomic trace factors only changes divisors on the real line, so the local argument survives all such corrections. Rational operations which remove the fractional branching altogether can still retain rational functions of $`B/A`$ inside $`L`$.

The obstruction also holds when different prime powers are combined. Fix finitely many distinct positive exponents $`j`$ and a finite algebraic auxiliary field $`L_0/\mathbb C(z)`$ unramified off the real projective line. It may already contain the square root and additional algebraic functions with real branch points. Adjoin $`v_j=Q_j(z)^{1/e_j}`$ for any positive integers $`e_j`$. The polynomials $`Q_j`$ have pairwise disjoint zeros by the absolute-height argument, and each has a simple nonreal zero. At such a zero for $`Q_j`$, small loops on the base field fix every other $`v_l`$ and all auxiliary branches, and act as a generator of the full cyclic group of order $`e_j`$ on $`v_j`$. Thus the extension over $`L_0`$ has the product of all these independent cyclic groups as Galois group. A germ single-valued about every such zero must belong to $`L_0`$. Equivalently, in a product of rational powers of the $`Q_j`$ at integer traverses, all noninteger net exponents must disappear before a meromorphic continuation over the upper half-plane is possible. For a real Laurent germ retaining any such branching, the same asymptotic Hankel obstruction follows.

## How nonreal Padé poles count negative directions

The following argument applies to any strictly proper real algebraic germ at infinity with an unavoidable nonreal branch point. Stahl's theorem gives the weak convergence of the pole counting measures of the reduced diagonal Padé approximants, normalized by $`N`$, to $`\omega_S`$. For a finite branch set the compact consists, up to irrelevant polar points, of finitely many analytic arcs on which the equilibrium measure has full support. A genuine branch point for every local sheet cannot be an isolated puncture of the single-valued domain. An arc therefore meets the open upper half-plane, of positive equilibrium mass. Real symmetry gives the same mass below the axis. [Stahl, *The convergence of Padé approximants to functions with branch points*](https://www.sciencedirect.com/science/article/pii/S0021904597931415). [A statement of the denominator distribution theorem](https://www.mathnet.ru/links/8b1463996ab9b0134ab89748dc686283/rm9448_eng.pdf#page=14).

Write the reduced approximant as $`P/Q`$, $`l=\deg Q\le N`$. Its first $`2l`$ moments agree with those of $`f`$, including at defective table entries. Indeed the defining unreduced pair of degrees at most $`N`$ satisfies $`Q_N f-P_N=O(z^{-N-1})`$. Dividing by $`Q_N`$ gives order at least $`N+\deg Q_N+1\ge2l+1`$. The reduced rational function is strictly proper. If $`l=0`$ there are no poles to count.

For $`l>0`$ its $`l`$ by $`l`$ Hankel form is a product form on the real algebra $`\mathbb R[X]/(Q)`$. The functional on a polynomial $`g`$ is the coefficient of $`z^{-1}`$ in $`g(z)P(z)/Q(z)`$, equivalently the sum of its residues at the finite poles. Multiples of $`Q`$ give zero. The product pairs on distinct primary components vanish by the Chinese remainder theorem. At a nonreal conjugate pair of poles of order $`j`$ the real primary algebra identifies with $`\mathbb C[\epsilon]/(\epsilon^j)`$ by Taylor expansion at the upper pole. The residue functional on that component is twice the real part of a complex-linear functional nonzero on $`\epsilon^{j-1}`$, since $`P,Q`$ are coprime. Its associated real product form is nondegenerate: for a nonzero element of lowest order $`h`$ test it against a suitable complex scalar times $`\epsilon^{j-1-h}`$. Multiplication of both arguments by $`i`$ negates the form. Its inertia is exactly $`(j,j)`$.

The $`l`$ by $`l`$ matrix is a principal submatrix of $`H_N`$. Thus each upper-half-plane pole counted with multiplicity contributes a lower bound of one to each inertia index. Weak convergence on the open upper half-plane gives the asserted lower density, without requiring nonsingularity of every $`H_N`$. The same reasoning applies to real Laurent germs outside $`L`$ above after removing their polynomial parts.

## A lower bound from the height and separation of a branch point

For the original moment germ let $`\Sigma`$ consist of the roots of $`A,B`$ and $`\pm2`$. Write $`R_0=\max_{\xi\in\Sigma}|\xi|`$ and take $`R=5R_0`$. Then $`S\subseteq\{|z|\le R\}`$. Indeed the disk of radius $`R_0`$ is admissible, giving $`\mathop{\mathrm{cap}} S\le R_0`$. Each nontrivial component of the finite arc system meets the branch set and has diameter at most four times its capacity. For the latter inequality project the continuum onto the line through its diameter endpoints: the projected interval has capacity one quarter of its length, and projection contracts pairwise distances in the transfinite diameter definition.

Fix a branch point $`\beta`$ in the upper half-plane, let $`h=\Im\beta`$, and let $`\Delta`$ denote the minimum distance between distinct points of $`\Sigma`$. Put $`r=\min(h,\Delta)/4`$. The component through $`\beta`$ contains a second point of $`\Sigma`$: otherwise a loop around this component and no other would continue the germ nontrivially in the single-valued domain. Such a separating loop exists because the finite arc system has connected complement. Follow a path in this component from $`\beta`$ up to its first exit from the radius-$`r`$ disk about $`\beta`$. This gives a subcontinuum $`\Gamma\subset S`$ with imaginary part at least $`h/2`$ and capacity at least $`r/4`$.

Put $`I=[-R,R]`$, $`K=I\cup S`$, and extend exterior Green functions by zero off their exterior domains. Sweeping the equilibrium distribution of $`K`$ onto $`I`$ gives that of $`I`$. The Green potential identity for these nested sets gives on $`\Gamma`$, up to sets of capacity zero,
```math
            g_I(z,\infty)=\int_{K\setminus I} g_I(z,t)\,d\omega_K(t).
```
Indeed the Green potential on the right equals $`g_I(z,\infty)-g_K(z,\infty)`$, by sweeping onto $`I`$, and $`g_K`$ vanishes there. Sweeping $`\omega_K`$ onto $`S`$ gives $`\omega_S`$ and preserves the contribution of mass already on $`S`$. Hence $`\omega_S(\mathbb C\setminus\mathbb R)\ge\omega_K(K\setminus I)`$. These are also the successive hitting distributions from infinity of the larger and the smaller sets. [Baratchart, Stahl and Yattselev on Green functions and balayage, Section 7](https://arxiv.org/abs/1108.4363).

For the interval use the map $`w=z/R+\sqrt{(z/R)^2-1}`$ with $`|w|>1`$. One has $`g_I(z,\infty)=\log|w|\ge\mathop{\mathrm{arsinh}}(h/(2R))`$ on $`\Gamma`$, by the imaginary part of $`z=R(w+w^{-1})/2`$. For $`t`$ outside $`I`$ and in the same disk let $`v`$ be its image. Then $`|w|,|v|\le1+\sqrt2`$ and $`|z-t|\le R|w-v|`$. The exterior disk formula gives
```math
     g_I(z,t)=\log\left|\frac{w\bar v-1}{w-v}\right|
                  \le\log\frac{7R}{|z-t|}.
```
Integrating against the equilibrium probability of $`\Gamma`$ bounds its mean by $`\log(7R/\mathop{\mathrm{cap}}\Gamma)\le\log(28R/r)`$, by the equilibrium potential bound. This probability gives no mass to polar sets. The nested-set identity and conjugation symmetry now yield
```math
       \omega_S(\{\Im z>0\})\ge
            \frac{\mathop{\mathrm{arsinh}}(h/(2R))}{2\log(28R/r)}.
```

For the arithmetic estimate put $`D=2d+2`$ and $`\ell=\log M(x)`$. The polynomial $`(T^2-4)AB`$ is monic integral and squarefree of degree $`D`$. Its Vandermonde has absolute value at least one from its integer discriminant. Write its determinant in the monic columns $`1,C_1,\ldots,C_{D-1}`$, with $`C_j(y+y^{-1})=y^j+y^{-j}`$. To each trace $`\xi`$ assign the larger root modulus $`r_\xi\ge1`$ of $`y+y^{-1}=\xi`$. One has $`\prod_\xi r_\xi=\exp((q+q/p)\ell)`$ and $`R_0\le2e^{q\ell}`$.

For the two nearest traces subtract the row of smaller $`r_\xi`$ from the larger. Their line segment lies in the closed confocal ellipse for the larger radius $`r_*`$, since these ellipses are convex and nested. There $`|C_j'(t)|=|jU_{j-1}(t/2)|\le j^2r_*^{j-1}`$ from the sum of $`j`$ Laurent monomials. All other rows have entries of absolute value at most $`2r_\xi^{D-1}`$. Hadamard's inequality gives
```math
       -\log\Delta\le D\log(2\sqrt D)+2\log D
                              +(D-1)(q+q/p)\ell .
```
Since $`\bar\beta\in\Sigma`$, one has $`h\ge\Delta/2`$ and $`r\ge\Delta/8`$. Substitution gives the stated arithmetic lower bound on the asymptotic inertia density. It depends on the actual nonreal height, which can decrease as the polynomial varies.

## A single nonreal pair

For the reciprocal quartic $`X^4-X^3+3X^2-X+1`$, the two traces are the roots of $`t^2-t+1`$. It is irreducible because $`t^2-4=t-5`$ has norm 21 in the quadratic trace field and cannot be a square. At $`q=4`$ the two polynomials are $`A=T^2+5T+7`$ and $`B=T^2-7T+31`$. They are separable and disjoint, so the branch and inertia argument applies directly. From the rational square root at infinity one obtains exact inertia pairs $`(3,5)`$ at $`N=8`$, $`(7,9)`$ at $`N=16`$, and $`(15,17)`$ at $`N=32`$. For example the coefficients used for $`s_j`$ are minus one half the coefficient at degree $`j+2`$ in the series
```math
           \sqrt{\frac{(1-4u^2)(1-7u+31u^2)}{1+5u+7u^2}} .
```
The original trace Hermite form has just one negative direction in this example. The transformed moments require an unbounded negative index, with the above positive lower density. Thus a replacement which allows only finitely many negative directions cannot extend the scalar positive-measure argument to this input. This obstruction concerns the chosen moment construction; a uniform Mahler gap for arbitrary reciprocal units remains open.

## The degree required to obtain a totally real trace coordinate

Let $`t=x+x^{-1}`$ and $`d=[\mathbb Q(t):\mathbb Q]`$. Suppose $`R\in\mathbb Q(T)`$ is nonconstant of degree $`k`$, finite at the arguments below, and is required to respect the trace power at this orbit:
```math
                         R(C_p(t))=C_p(R(t)).
```
If $`d>2pk`$ this equality holds as a rational function identity. Indeed both compositions have degree $`pk`$, so a nonzero cross-multiplied numerator has degree at most $`2pk`$. Every nonconstant rational function commuting with $`C_p`$ equals $`\epsilon C_n`$ for some $`n\ge1`$ and $`\epsilon\in\{1,-1\}`$ satisfying $`\epsilon^{p-1}=1`$. Here is a direct proof. Its finite set of poles on the sphere is totally invariant under $`C_p`$, since the only pole of $`C_p`$ is infinity. A finite point $`y+y^{-1}`$ has at least $`p^j/2`$ preimages under $`C_p^{\circ j}`$, by taking all $`p^j`$th roots of $`y`$ and identifying inverse pairs. Thus the only pole of $`R`$ is infinity, so $`R`$ is a polynomial.

In a neighborhood of infinity define the growing Laurent branch $`h`$ by $`h+h^{-1}=R(z+z^{-1})`$. Commutation gives $`h(z^p)=h(z)^p`$ by comparing the growing branches. If $`h(z)=a z^n(1+c z^{-l}+\cdots)`$ with $`l>0`$ the first nonconstant correction and $`c\ne0`$, the two sides have relative corrections at different orders, $`pl`$ and $`l`$. Thus $`h(z)=az^n`$ with $`a^{p-1}=1`$. Invariance of $`az^n+a^{-1}z^{-n}`$ under $`z\mapsto z^{-1}`$ gives $`a=\pm1`$, as claimed. Consequently if $`t`$ has a nonreal conjugate then so does $`R(t)`$, by persistence under powers proved above. The degree restriction concerns rational transformations whose coefficients may vary with the input.

There is also a restriction without a commutation assumption. For a reduced reciprocal unit of sufficiently high degree at bounded measure, its inverse pairs split into $`t_0`$ blocks of size $`b`$, with independent alternating actions on every block and $`t_0\ll_{B_0}(\log(6d))^{212}`$. The labels are exactly the trace conjugates. For any nonconstant rational $`R`$ of degree $`k\lt b`$ defined over the rationals and finite at $`t`$, every fiber among these conjugates is a singleton. Two labels of one block in the same fiber would put that entire block into the fiber by two-transitivity. Two labels from distinct blocks in the same fiber have the same consequence by moving the first label with its own alternating group while fixing the second. A fiber of a nonconstant degree-$`k`$ map contains at most $`k`$ points. Hence $`\mathbb Q(R(t))=\mathbb Q(t)`$ and exactly the same numbers of conjugates are real and nonreal. [Independent alternating actions and the quantitative block size](independent-alternating-actions-on-all-blocks.md).

When $`t`$ has fewer than $`b`$ conjugate pairs of nonreal roots, every proper subfield of $`\mathbb Q(t)`$ is totally real. In fact an involution moving any block to another would move at least $`2b`$ points, so complex conjugation fixes every block setwise, and so do all its group conjugates. For any primitive generator of a proper subfield its Galois fibers are unions of entire blocks by the same two-transitivity argument. All conjugates of that generator are therefore real. The maximal proper subfield is the field fixed in the trace splitting field by the stabilizer of the block containing $`t`$: it has degree $`t_0`$ and its relative index in $`\mathbb Q(t)`$ is $`b`$. The conclusion permits subfields of that block field. In the special case of exactly one pair of nonreal roots, complex conjugation is a transposition in one block. Its conjugates within that block generate the symmetric group, and block transitivity gives the full product of symmetric groups on the blocks inside the trace splitting group.
