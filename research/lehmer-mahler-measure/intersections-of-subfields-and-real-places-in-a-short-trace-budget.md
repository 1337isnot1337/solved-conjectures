# Totally real traces along a tower and the cost of real places outside a subfield

For a number field $`F`$ of degree $`n`$ and $`y\in\mathcal O_F`$, put $`G_F(y)=2n h(\beta)`$ where $`\beta+\beta^{-1}=y`$ and $`h`$ is the absolute logarithmic Weil height. The positive values correspond to nontorsion lifts. Let $`h_F`$ be the least positive value. These are the masses governing the [unmarked ellipse budget](an-unmarked-simplex-of-place-budgets-for-the-full-mahler-gap.md).

Fix $`b,D\ge1`$. Suppose $`F_0\subseteq\cdots\subseteq F_l=F`$ is a tower with $`[F_0:\mathbb Q]\le b`$. Each step may independently be either normal, of any degree, or of degree at most $`D`$, without normality. The length is unrestricted. **For every totally real $`y\in\mathcal O_F`$ of positive mass and every $`\eta>0`$ one has**
```math
                 G_F(y)\gg_{b,D,\eta}n^{1-\eta}.                         \tag{1}
```
The hypothesis concerns the conjugates of $`y`$. The field $`F`$ can have complex places and $`y`$ can belong to a proper subfield. In particular (1) holds for $`h_F`$ itself whenever $`F`$ is totally real. An effective uniform version is
```math
 G_F(y)\ \ge\ n\exp\!\left[-C_{b,D}
       (\log(3n))^{3/4}(\log\log(3n))^{1/4}\right].                    \tag{2}
```
The order of the exponent of $`n`$ in (1) cannot exceed one: the rational trace $`3`$ has mass $`n\log((3+\sqrt5)/2)`$ in every field.

For an arbitrary field a second bound uses its intermediate fields and its number of complex places. In particular, suppose $`F`$ contains subfields $`K_i`$ of absolute degrees at least $`S`$, with intersection $`K`$, and put $`k=[F:K]`$, $`s=r_2(F)`$. There is an absolute constant $`c>0`$ such that every integral trace of positive mass satisfies
```math
 G_F(y)\ \ge\ \min\!\left\{
 \frac{c\sqrt S}{\log^{13}(12n^2)},\quad
 \max\!\left(1,\left\lceil\frac{k-2s}{2}\right\rceil\right)h_K\right\}.
                                                                          \tag{3}
```
Below the first threshold, $`4s<k`$ even forces $`y^2\in K`$. If $`y`$ itself is totally real, $`y^2\in K`$ holds without this signature condition, giving $`G_F(y)\ge\lceil k/2\rceil h_K`$ there. These are statements about the original trace, independent of how its polynomial is presented. The last section gives mixed-signature fields with two large subfields of fixed intersection, $`k-2s=1`$, and positive mass below $`\log2`$. The estimates leave the unrestricted Lehmer conjecture open.

## Why the degree of a squared trace detects independent lifts

Set $`x=y^2-2`$, with lift $`\alpha=\beta^2`$. If $`y`$ is totally real and $`G_F(y)>0`$, all conjugates of $`x`$ are at least $`-2`$, and one exceeds $`2`$. Indeed the unit $`\beta`$ has a conjugate off the circle by Kronecker's theorem. A real trace at that place forces the conjugate lift to be real.

Two multiplicatively dependent conjugates of $`\alpha`$ have **the same trace**. Their equal positive height makes one a root of unity times the other or its inverse. Move the first to an expanding place by an absolute Galois automorphism. Both lifts there have modulus different from one, and their traces are real and at least $`-2`$. Thus both lifts are positive real. The intervening root of unity is one. The same reasoning applies to either orientation selected above a conjugate of $`x`$.

For any intermediate ground field $`K`$, let $`r`$ be the rank modulo torsion of all the $`K`$-conjugates of $`\alpha`$ and put $`e=[K(x):K]`$. The finitely generated group they span modulo its torsion is free of rank $`r`$. Its Galois action factors through a finite subgroup of $`\mathrm{GL}_r(\mathbb Z)`$. Distinct conjugates of $`x`$ give distinct rational lines in this group. They lie in a single orbit, so
```math
                         e\le 3^{r^2}.
```
Here reduction modulo three is injective on a finite subgroup of the integral general linear group. This use of the bounded-rank argument needs no normality of $`K(x)/K`$. [Amoroso–Masser, Lemma 2.2 and Remark 2.3](https://doi.org/10.1112/blms/bdw057).

## A single step in an arbitrarily long tower

Choose an integer $`j\ge2`$ and put $`N=3^{(j-1)^2}`$, $`e_i=[F_i(x):F_i]`$. The $`e_i`$ decrease weakly to $`e_l=1`$. If $`e_0\le N`$, the absolute degree of $`\alpha`$ is at most $`2bN`$. Dobrowolski's lower bound, with the finitely many small degrees included, gives
```math
 h(\alpha)\gg [\,2bN\log^3(6bN)\,]^{-1}.                              \tag{4}
```
Otherwise there is a step $`e_i\le N<e_{i-1}`$. At least $`j`$ conjugate lifts over $`F_{i-1}`$ are multiplicatively independent, by the preceding orbit bound. On a normal step every $`F_{i-1}`$-embedding preserves $`F_i`$ as a set, so every one of their traces has degree $`e_i\le N`$ over $`F_i`$. On a step of degree at most $`D`$, one has $`e_{i-1}\le D e_i\le DN`$ and uses $`F_{i-1}`$ directly. The joint absolute degree of the $`j`$ selected lifts is therefore at most $`J=n(2DN)^j`$ in both cases.

The product bound of Amoroso and Viada yields
```math
 h(\alpha)\ge J^{-1/j}
   \big(1050j^5\log(3J)\big)^{-j(j+1)^2}.                            \tag{5}
```
All selected heights equal $`h(\alpha)`$ and $`G_F(y)=n h(\alpha)`$. For fixed $`j`$, equations (4) and (5) give (1) upon choosing $`1/j<\eta`$. To obtain (2), let $`L=\log(3n)`$ and for large $`n`$ choose $`j=\lfloor(L/\log L)^{1/4}\rfloor`$. In (4) the logarithmic loss is $`O_b(j^2)`$. In (5) it is at most
```math
      L/j+O_D(j^2)+O(j^3\log L)
                \ll_{b,D} L^{3/4}(\log L)^{1/4}.
```
Indeed $`\log(3J)\le L+O_D(j^3)`$. Increasing the constant covers smaller degrees. This argument crosses a single degree threshold. No estimate deteriorates with the length of the tower. [Amoroso–Viada, Corollary 1.6, reproduced as Jenvrin, Theorem 2.1](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.1329.pdf#page=4). [Dobrowolski's height bound](https://doi.org/10.4064/aa-34-4-391-401).

An auxiliary field can be used in (2) as well. If a totally real trace $`y`$ of bounded positive mass in its degree-$`n`$ native field is contained in the last field of such a tower, of degree $`d`$, then $`h(\beta)\ll 1/n`$ independently of that overfield. Applying (2) at $`d`$ gives $`\log(3d)\gg_{b,D}(\log n)^{4/3}/(\log\log n)^{1/3}`$ in growing native degree at fixed mass ceiling. The next result gives exact step sizes for the known alternating-block action.

## The least possible largest step for a reduced reciprocal trace

Let $`\alpha`$ be a reciprocal unit of bounded Mahler measure whose distinct conjugates have nontorsion ratios, and let $`t=\alpha+\alpha^{-1}`$ have degree $`n`$. In sufficiently large degree the Galois group of the trace splitting field $`L`$ has $`c`$ minimal blocks of $`s=n/c`$ trace labels and contains the independent natural alternating groups on these blocks. Moreover $`s-1\gg n/\log^{26}(3n)`$ at fixed measure ceiling by the ordered-pair subdegree bound within a block. In particular $`c\le s`$ and $`c!\le s!/2`$ for large $`n`$. These arithmetic inputs hold in all signatures and apply in particular to every large-degree Salem trace of bounded measure. [Independent alternating-block theorem](independent-alternating-actions-on-all-blocks.md). [Ordered-pair estimate](spectral-bounds-for-galois-invariant-averages-of-short-trace-powers.md).

Consider towers from $`\mathbb Q`$ whose last field contains $`t`$, with arbitrary auxiliary fields and arbitrary length. Minimize the largest degree of a step over all qualifying towers. The two exact minima are
```math
 \begin{array}{c|c}
 \text{allowed steps} & \text{minimum possible largest degree}
 \\ \text{arbitrary finite extensions} & s
 \\ \text{normal extensions, also permitting steps of degree at most fixed }D & s!/2 .
 \end{array}
```
The same minima hold if the tower may begin at any field of fixed bounded degree instead of $`\mathbb Q`$.

For the lower bounds, restrict the groups fixing successive tower fields to $`L`$. Their images $`H_i\le\mathrm{Gal}(L/\mathbb Q)`$ form a descending chain. The image indexes are at most the corresponding field degrees, and on a normal step $`H_{i+1}\lhd H_i`$. Let $`A\simeq A_s`$ be the alternating group acting on the block of the chosen label. The starting subgroup contains $`A`$, also when the initial field has degree below $`s`$: the action on its cosets would otherwise embed $`A_s`$ in a symmetric group of smaller degree, impossible by order and simplicity. The last subgroup stabilizes the chosen label and does not contain $`A`$. At the first loss, $`A\cap H_{i+1}`$ is a proper subgroup of $`A_s`$, of index at least $`s`$ by the same coset argument. If the step is normal the intersection is normal in $`A`$, hence trivial, and the degree is at least $`|A_s|`$. Since $`s>D`$, a permitted bounded-degree step cannot cause the first loss. In the primitive natural action the first normal loss even fixes all of $`L`$: its image centralizes $`A_n`$ because the commutators belong to the trivial intersection, and the centralizer of $`A_n`$ in $`S_n`$ is trivial.

Both bounds are attained. For arbitrary steps adjoin the field of the chosen block, of degree $`c`$, then the chosen trace, of relative degree $`s`$. For normal steps first take the splitting field of the action on the $`c`$ blocks, of degree at most $`c!`$. The polynomial of the chosen block is now defined over this field. Its splitting field over it has group contained in $`S_s`$ and contains the chosen trace. First take its sign subfield if necessary, of degree two, then its splitting field over the sign subfield, a normal step of degree at most $`|A_s|=s!/2`$. The lower bounds show the maxima are exactly as stated. In particular one normal step has logarithmic degree $`\gg n/\log^{25}(3n)`$ at any fixed measure ceiling if all nonnormal steps have bounded degree.

## Intersection fields and the contribution of the nonreal embeddings

There is a more general graph version of (3). In a normal closure of $`F/\mathbb Q`$, make a graph on the $`n`$ embeddings of $`F`$. Join distinct vertices with image fields $`F_1,F_2`$ if $`[F_1F_2:F_1]\le B`$, for a real $`B\ge1`$. Its components form a Galois-invariant partition. The stabilizer of the component of the identity contains the stabilizer of that embedding; its fixed field $`K_B`$ lies in $`F`$. The identity component consists of exactly the embeddings fixing $`K_B`$: the component stabilizer acts transitively on it since any group element carrying the identity vertex into the component preserves that component.

If $`G_F(y)< c\sqrt{n/B}/\log^{13}(12nB)`$, the lifts of the two trace values at endpoints of every edge are dependent. Their joint degree is at most $`4nB`$, and both heights are $`G_F(y)/(2n)`$, so this follows from Pontreau's bound with $`c=2\cdot10^{-21}`$. Either choice above one vertex lies on the same rational line. Along paths, every $`K_B`$-conjugate of the initial lift is on its line. This applies even if the two conjugate images of $`F`$ happen to be equal.

For the specified fields $`K_i`$, take $`B=n/S`$. Two embeddings agreeing on $`K_i`$ have $`[F_1F_2:F_1]\le [F:K_i]\le B`$. In the absolute normal closure the subgroups fixing the $`K_i`$ generate the subgroup fixing $`\bigcap_iK_i=K`$, by the Galois correspondence. Their orbits from the identity vertex stay in its component, and their products preserve the component since the graph is equivariant. Thus $`K_B\subseteq K`$ and all $`K`$-conjugate lifts are on one line as well. [Pontreau, Corollary I.1](https://www.impan.pl/shop/en/publication/transaction/download/product/82160#page=3). [Connected graph and relative class products](descent-of-native-trace-budgets-in-normal-extensions-and-towers.md#a-graph-criterion-for-descent-without-increasing-the-mass).

For either resulting field $`K`$ (also $`K=K_B`$ in the graph version), put $`e=[K(y):K]`$. The class-product descent applied with ambient field $`K(y)`$ gives
```math
               h_K\le G_{K(y)}(y)=\frac ek G_F(y).
```
Only dependence of the relative conjugates is needed for that descent. At an absolute embedding chosen so the initial lift has nonunit modulus, all relative conjugate lifts have the same modulus up to inversion. On these two circles there are at most two distinct real traces, since a nonunit-modulus lift with real trace is real. Each of the $`e`$ trace values occurs $`k/e`$ times among the embeddings of $`F`$ extending the chosen embedding of $`K`$. Consequently at least $`k-2k/e`$ of these embeddings are nonreal. This gives $`k/e\ge(k-2s)/2`$ and proves (3), with integral rounding since $`k/e=[F:K(y)]`$.

Suppose $`4s<k`$. The chosen embedding of $`K`$ must be real, since a nonreal one already accounts for a full fiber of nonreal embeddings. If any of the $`e`$ trace values there is nonreal, at least $`\max(2,e-2)\ge e/2`$ are nonreal: complex conjugation pairs them, and at most two are real. This requires at least $`k/2`$ nonreal embeddings of $`F`$, a contradiction. All the trace values are therefore among two opposite real numbers. Their squares coincide, proving $`y^2\in K`$. For totally real $`y`$ the trace values at this fiber are already real, without any counting assumption.

## A mixed-signature example with two large nonnormal factors

Take a fixed Salem number $`1<\lambda<2`$ of degree $`2d`$, let $`E=\mathbb Q(\lambda)`$ and $`K=\mathbb Q(\lambda+\lambda^{-1})`$. For positive odd $`m`$ put
```math
 \beta_m=\lambda^{1/m}>0,\qquad t_m=\beta_m+\beta_m^{-1},
 \qquad F_m=\mathbb Q(t_m).
```
In a basis of the free part of the unit group of $`E`$, let $`c_0`$ be the gcd of the coordinates of $`\lambda`$. Whenever $`\gcd(m,c_0)=1`$, the extension $`E(\beta_m)/E`$ has degree $`m`$. Indeed if its degree is $`l`$, then $`(N\beta_m)^m=\lambda^l`$ forces $`m\mid lc_0`$, and $`l\le m`$. Also $`K\subset F_m`$ by the Chebyshev identity $`C_m(t_m)=\lambda+\lambda^{-1}`$. Since $`\lambda=\beta_m^m`$, the absolute degree of $`\beta_m`$ is $`2dm`$. The quadratic lift and the degree-$`m`$ Chebyshev equation give $`[F_m:K]=m`$ and $`G_{F_m}(t_m)=\log\lambda`$ exactly.

Choose distinct odd primes $`a,b`$ tending to infinity away from $`c_0`$, and put $`m=ab`$. Then $`F_a,F_b\subset F_m`$ by the same identity, their relative degrees are coprime, and
```math
             F_a\cap F_b=K,\qquad F_aF_b=F_m.
```
At the expanding real place of $`K`$ the equation $`C_m(T)=\lambda+\lambda^{-1}`$ has just one real solution: below $`-2`$ its values are negative since $`m`$ is odd, while on $`[-2,2]`$ they are at most two. At each compact real place the right side lies strictly between $`-2`$ and $`2`$, and all $`m`$ solutions are real. Thus $`2r_2(F_m)=m-1`$ and $`k-2s=1`$. Both $`F_a/K`$ and $`F_b/K`$ are nonnormal, since each has mixed real and nonreal extensions of the expanding place. The native boxes of total budget $`\log2`$ admit this noncompact trace for a positive set of allocations, at unbounded degrees and bounded intersection field. This example does not have measure tending to one.

The [exact PARI/GP replay](verify_sparse_subfield_trace_budgets.gp) checks the compositum, intersection degrees, signatures and powered trace on the quartic Salem input $`X^4-X^3-X^2-X+1`$. It also verifies the natural $`S_5`$ action on Lehmer's quintic trace field, where the minima for arbitrary and normal steps are $`5`$ and $`60`$.
