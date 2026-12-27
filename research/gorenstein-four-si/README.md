# First differences of Gorenstein Hilbert functions in four variables

OpenAI Codex and Cinna Davis, 27 December 2026

Research draft for [the codimension-four SI question](https://github.com/1337isnot1337/solved-conjectures/issues/3189). This is a partial result. It leaves open the case of high socle degree and high initial degree together.

Let $`A=S/I`$ be standard graded Artinian Gorenstein of socle degree $`e`$ over a field of characteristic zero, where $`S`$ is a polynomial ring in four variables and $`I_1=0`$. Write $`h_j=\dim A_j`$, $`h_{-1}=0`$, $`D_j=h_j-h_{j-1}`$ and $`m=\lfloor e/2\rfloor`$. The initial degree $`\alpha`$ is the least degree of a nonzero relation. By symmetry, the Stanley–Iarrobino (SI) property says exactly that $`D_0,\ldots,D_m`$ is the start of a Hilbert function of a standard graded algebra.

**Theorem.** If $`e\le47`$ or $`\alpha\le21`$, the Hilbert function is SI. More precisely, any failure of Macaulay growth from $`D_i`$ to $`D_{i+1}`$, $`i+1\le m`$, would require
```math
  p=i+2-(D_{i+1}-D_i)\ge24,\qquad
  \alpha\ge22,\qquad
  \dim(0:_A L)_{i-1}\ge4p-8
```
for a general linear form $`L`$.

[Migliore, Nagel and Zanello, pp. 2 and 13](https://arxiv.org/pdf/math/0703901#page=2) ask the SI question and prove the property for $`h_4\le33`$. We use the recent [unimodality result](https://doi.org/10.5281/zenodo.25493846), specifically its [two-section theorem and lifting identity (3)](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/445650e66fc7b0d0820f1601bf4938e8b31c83d9/results/algebra-and-coding/r402-codimension-four-unimodality/supporting/codimension-four-gorenstein-unimodality-high-characteristic.md). We adapt the contraction and pencil arguments of [R401, §§2 and 4](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/445650e66fc7b0d0820f1601bf4938e8b31c83d9/results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md). The new estimate compares the two kernels of a single pencil with the restrictions of the relations to a general line.

## 1. Relations on a line

Extend scalars to an algebraically closed field. The two-section theorem applies to every standard graded Artinian Gorenstein quotient of $`S`$, including presentations with linear relations. It gives unimodality and
```math
                  (A/(L,M))_j=0\qquad (j>m)
```
for two general linear forms. In particular the differences under consideration are nonnegative.

Write $`N_i=\binom{i+2}2`$ and $`T(q)=\binom{q+1}2`$, with zero values at negative arguments. Put
```math
   t_i=\dim I_i-\dim I_{i-1}=N_i-D_i .
```
Suppose there is a failure as in the theorem, with $`i\ge1`$ since $`D_0=1,D_1=3`$. Write $`c=D_{i+1}-D_i`$. Necessarily $`c>0`$. Set $`B=A/LA`$, $`b_j=\dim B_j`$, $`k=e+1-i`$ and $`s=\dim(0:_A L)_{i-1}`$. Then
```math
       s=b_k,\qquad D_i=b_i-s,\qquad c=b_{i+1}-b_i-(b_{k-1}-b_k).
```
The first equality follows by the perfect socle pairing, the second by rank and nullity and the third by the same formulas at $`i+1`$. Since $`k>m`$, multiplication by $`M`$ onto $`B_k`$ is surjective. Consequently
```math
             c\le b_{i+1}-b_i\le\dim (A/(L,M))_{i+1}\le i+2.
```

For $`1\le c\le i+2`$ a failure requires
```math
                      t_i>T(p),\qquad p=i+2-c.                    \tag{1}
```
Indeed $`N_i-T(p)`$ is the sum of the first $`c`$ terms $`i+1,i,\dots`$, allowing a final zero. For $`c\le i`$ these are precisely the first terms of the degree-$`i`$ Macaulay expansion at that threshold. Increasing each binomial index and its upper argument by one adds $`c`$. For $`c=i+1,i+2`$ the threshold is $`N_i`$, whose permitted increase is $`i+2`$. The permitted increase is nondecreasing with the entry, as is also seen by adding successive monomials to a colex segment and counting extensions by their smallest variable or earlier variables.

For later use, a nonzero form $`P`$ of degree $`d\le i`$ gives
```math
     \dim (I:P)_{i-d}-\dim (I:P)_{i-d-1}\le N_{i-d}.              \tag{2}
```
This follows from unimodality of $`S/(I:P)`$, Gorenstein of socle degree $`e-d`$ if $`P\notin I`$, using $`i-d\le(e-d)/2`$. When $`P\in I`$ it is equality. Thus $`I_i`$ cannot have a common factor of degree $`d\ge c`$. Otherwise all of $`I_{i-1}`$ is divisible by the factor too, and (2) gives $`t_i\le N_{i-d}\le T(p)`$.

Let $`U`$ be the restriction of $`I_i`$ to the general projective line $`\lambda`$ cut out by $`L,M`$. It is nonzero by (1). In its binary polynomial ring $`R`$ define
```math
 U_j=\{v\in R_{i-j}:R_jv\subset U\},\qquad a_j=\dim U_j,\qquad a=a_0 .
```
Use zeros beyond degree $`i`$. We have $`\dim R_1 U_j=2a_j-a_{j+1}`$ by the single relation between the two variables, and $`R_1 U_j\subset U_{j-1}`$ for $`j\ge1`$. Thus $`a_j`$ is decreasing to zero with nonincreasing successive drops. Equivalently there are positive integers $`q_1\ge\dots\ge q_w`$ such that
```math
 a_j=\sum_{\nu=1}^w(q_\nu-j)_+,\qquad
 a=\sum_\nu q_\nu,\qquad
 w=a-a_1,\qquad
 a+w=\dim R_1 U\le p.                                             \tag{3}
```
The last inequality follows since $`R_1U`$ is in the restriction of $`I_{i+1}`$, which has dimension at most $`i+2-c`$.

If $`w=1`$ then $`U=gR_{a-1}`$, by taking $`g`$ from the one-dimensional space $`U_{a-1}`$. Its common factor has degree $`i+1-a\ge c`$. Restricting a fixed system to a general line preserves the degree of its greatest common divisor, since the base locus after dividing it out has codimension at least two. This contradicts (2). Hence $`w\ge2`$.

## 2. What the two kernels cost

Write $`J`$ for the image of $`I`$ in the plane ring $`S/(L)`$. We need
```math
              \dim(J_i:M^d)\le \sum_{j\ge d} a_j                 \tag{4}
```
where the colon consists of degree $`i-d`$ forms in that ring whose $`M^d`$-multiple is in $`J_i`$. Here and later we use the following elementary lifting rule. In a standard graded ring let $`H`$ be a general linear nonzerodivisor and $`V`$ a fixed space of forms of degree $`l`$. Let $`V_j`$ denote the degree $`l-j`$ solutions of $`H^j v\in V`$ and $`Z_j`$ their images modulo $`H`$. Then
```math
     \dim V_d=\sum_{j\ge d}\dim Z_j,\qquad S_1 Z_j\subset Z_{j-1}
                   \quad(j\ge1).
```
The kernel for restriction on $`V_j`$ is $`H V_{j+1}`$. Extend any solution rationally near a general $`H`$ by solving linear equations of constant rank. Differentiation in a linear direction $`Y`$ gives $`H^{j-1}(jYv+H\dot v)\in V`$. Reduction modulo $`H`$ proves the inclusion. Applied to $`J_i`$ with $`H=M`$, the inclusion gives $`Z_j\subset U_j`$, proving (4). Since $`t_i=\dim J_i+s`$, we obtain
```math
             s>T(p)-\sum_\nu T(q_\nu).                           \tag{5}
```

Put $`W=(0:_A L)_{i-1}`$ and $`W'=(0:_A L)_{e-i}`$. These are the two kernels of the pairing
```math
         A_{i-1}\times A_{e-i}\longrightarrow A_e,\qquad (u,v)\mapsto Luv .
```
Fix an identification $`A_e\simeq\mathbf k`$. Write
```math
               x_l=\dim M^{k-l}W\qquad(0\le l\le k).
```

**Pencil inequality.** We have
```math
            \dim I_{i-1}+\sum_{l=0}^{k}x_l
                    \le\sum_\nu \binom{q_\nu+1}3 .               \tag{6}
```

To prove this, move $`L`$ along $`L+zM`$ and let $`E,E'`$ be the spans of the respective moving kernels of the two degrees, over a dense open set of parameters. Then $`LEE'=0`$. In fact for distinct parameters the two corresponding linear forms span $`L`$ and each annihilates its own kernel. The identity extends to equal parameters by rational variation. Modulo the two radicals the pairing is perfect, so orthogonality gives
```math
              h_{i-1}-s\ge\dim LE+\dim LE'.
```
Take a regular local section $`u_0+zu_1+\cdots`$ of the first kernel through an arbitrary $`u_0\in W`$. Its coefficients belong to $`E`$, and
```math
                 L^{d+1}u_d=0,\qquad L^d u_d=(-M)^d u_0 .
```
Thus for $`d=1,\dots,k`$ the images $`Lu_d`$ contribute at least $`\dim M^dW`$ new dimensions, by applying $`L^{d-1}`$ to kill all preceding contributions. The other kernel works the same way. By duality $`W'=B_i^*`$, and the rank of its contraction by $`M^d`$ is $`N_{i-d}-\dim(J_i:M^d)`$. Therefore
```math
 h_{i-1}-s\ge \sum_{l=0}^{k-1}x_l+
                    \sum_{d=1}^i\big(N_{i-d}-\dim(J_i:M^d)\big).
```
Now $`\sum_{d=1}^iN_{i-d}=\dim S_{i-1}`$ and $`x_k=s`$. Sum (4) and use $`\sum_{j\ge1} j(q-j)_+=\binom{q+1}3`$ to get (6).

For $`m\le l\le k`$ we have $`x_l=s`$, since on $`B_{l+1}^*`$ contraction by $`M`$ is injective whenever $`l+1>m`$. Moreover $`x_0,\dots,x_m`$ is a Hilbert function in at most three variables. Here are details of the contraction argument from [R401, §2](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/445650e66fc7b0d0820f1601bf4938e8b31c83d9/results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md). View $`W`$ as degree-$`k`$ forms in the dual of the plane ring. Write $`C_l=M^{k-l}W`$ and $`D'_l=\ker(M:C_l\to C_{l-1})`$ with $`C_{-1}=0`$. The maps are surjective. Contraction by any linear form $`Y`$ carries $`D'_l`$ to $`D'_{l-1}`$ for $`l\ge1`$. Indeed for an element $`M^{k-l}v`$ of $`D'_l`$ differentiate $`M^{k-l+1}v(M)=0`$ in direction $`Y`$, using a rational section $`v(M)\in W`$. The result puts $`YM^{k-l}v`$ in $`C_{l-1}`$, and $`M`$ kills it. Thus the $`D'_l`$ form an inverse system annihilated by $`M`$, giving a Hilbert function in two variables. Adjoin one polynomial variable to take its partial sums $`x_l`$. Here $`s>0`$ by (3), (5), and $`x_0=1`$ by polarization.

## 3. A long row on the general line

Put $`n=p-2`$ and $`b=n-q_1`$. Then $`1\le b`$ and $`\sum q_\nu\le n`$. A Hilbert function in three variables normalized by $`N_l`$ is nonincreasing. This follows for a monomial initial ideal by deleting a uniformly random letter from a uniformly random monomial of degree $`l+1`$. It gives a uniform monomial of degree $`l`$, and divisors of standard monomials are standard. As $`k\ge m+2`$ and $`m\ge i+1\ge p`$, we have
```math
       \sum_{l=0}^k x_l\ge \left(\frac{m+3}3+k-m\right)s
                           \ge\frac{n+7}3s .                       \tag{7}
```
If $`q_1\le n/2`$ then $`\sum q_\nu^2\le n^2/2`$ and $`\sum q_\nu^3\le n^3/4`$. Inequality (5) gives $`s>n^2/4`$, contradicting (6) and (7). In particular $`q_1>q_2`$. Concentrating the remaining sum into a single part gives
```math
  s>2n+3+b(n-b),\qquad
  2(n+7)s\le n^3-n-3n b(n-b).
```
Hence $`n^2>4n+5b(n-b)`$. Since $`n>2b`$, solving the quadratic yields
```math
 n>\frac{5b+4+\sqrt{5b^2+40b+16}}2,\qquad
 p>\frac72 b+7\quad (b\ge2),                                     \tag{8}
```
where the second bound uses $`\sqrt{5b^2+40b+16}\ge2b+6`$.

On the line, $`U_{q_2}`$ is $`g_\lambda R_{q_1-q_2-1}`$ where $`g_\lambda`$ spans $`U_{q_1-1}`$ and has degree $`i+1-q_1`$. This follows by the inclusion of multiples and the dimension formula (3). We call the factor fixed if it is the restriction up to scalar of one polynomial $`P`$ of that degree in $`S`$.

**Fixed factor estimate.** If the factor is fixed then
```math
           t_i\le T(q_1)+\sum_{\nu\ge2}\binom{q_\nu+2}3 .           \tag{9}
```
For the part of the relations divisible by $`P`$ this is (2). To bound the remaining part work in $`S/(P)`$. Both generic linear cuts are nonzerodivisors at their respective steps. On the final line the space of forms of degree $`i-j`$ whose degree-$`j`$ multiples are in the image of $`U`$ is just the image of $`U_j`$, since $`U`$ contains all multiples of $`g_\lambda`$ of degree $`i`$. Its dimension is $`a_j-(q_1-j)_+`$. Apply the lifting rule of §2 first with $`L`$ and then, to each resulting space modulo $`L`$, with $`M`$. A piece at the two indices $`u,v`$ has all degree-$`(u+v)`$ multiples in the image of $`U`$. Thus the image of $`I_i`$ modulo $`P`$ has dimension at most
```math
              \sum_{u,v\ge0}\sum_{\nu\ge2}(q_\nu-u-v)_+
                        =\sum_{\nu\ge2}\binom{q_\nu+2}3 ,
```
as required.

In particular a fixed factor forces $`b\ge20`$. Indeed (1) and (9) give $`T(p)-T(n-b)<\binom{b+2}3`$, or $`6p<(b+1)(b+3)`$. This is impossible for $`b=1`$, and for $`2\le b\le19`$ it contradicts (8) since $`(b+1)(b+3)\le21b+42`$.

We next rule out $`q_2=1`$, including moving factors. For such a value take a general plane $`H`$ defined by $`L`$. The image $`V_H`$ of $`(I_i:L)`$ modulo $`L`$ is nonzero. Indeed the colon is nonzero since $`s>0`$, and if the first layer vanished then all deeper layers would vanish by the lifting rule in a polynomial ring. For a general line in $`H`$ the restriction of $`V_H`$ lies in $`U_1`$, by that same rule. Thus every member of $`V_H`$ vanishes on the roots of $`g_\lambda`$.

This implies the factor is fixed. For clarity we give the incidence argument from [the two-section theorem, §§2–3](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/445650e66fc7b0d0820f1601bf4938e8b31c83d9/results/algebra-and-coding/r402-codimension-four-unimodality/supporting/codimension-four-gorenstein-unimodality-high-characteristic.md). The binary equation is rational in the general line by kernel elimination. Take the reduced incidence of its roots over the open set of general lines. Each component dominating the lines has dimension four, with finite fibres over the lines. If a component dominated projective three-space, then through a general point $`x`$ its fibre would contain an open part of a curve of directions in the projective plane of lines through $`x`$. The directions in a general plane through $`x`$ form a line meeting this curve away from the finitely many excluded directions. Thus after adjoining a plane through the line the incidence dominates point-plane flags. It also dominates line-plane flags, and is irreducible on the chosen component since the added choice is a projective line. We can therefore impose the generic conditions on the line in the plane while retaining dominance. For a general $`H`$ the roots would sweep a dense subset of $`H`$ and $`V_H`$ would vanish, a contradiction.

Each point image must then have dimension two, since a fibre of lines through a point has dimension at most two. The component is dense in the incidence of the resulting irreducible surface with lines through its points. General lines meet the surface transversely, with different surfaces giving disjoint sections. The multiplicity of the binary root is generically constant on each component. Multiplying the surface equations to those powers gives the required fixed polynomial. Now (9) would give $`t_i\le T(q_1)+w-1\le T(n)`$ when $`q_2=1`$, contradicting (1). We have proved
```math
                              q_2\ge2.                            \tag{10}
```

## 4. Numerical consequences

Here is a useful form of Macaulay's bound. If a Hilbert function in at most three variables has value at least $`s_0`$ at degree $`m\ge p`$ and $`s_0\le N_p`$, then the sum through $`m`$ is at least the total number of monomials of degrees $`0,\ldots,p`$ dividing the first $`s_0`$ degree-$`p`$ monomials in colex order. We order first by increasing exponent of the last variable, then by increasing exponent of the middle variable.

For a fixed final degree $`d`$ this divisor bound is Macaulay's theorem applied backwards, since each lower shadow of a colex segment is again a colex segment. We verify monotonicity in $`d`$. The rows of the segment have capacities $`d+1,d,\ldots,1`$. For $`u`$ full rows followed by $`v=s_0-\sum_{j=0}^{u-1}(d+1-j)`$ entries, the total number of divisors is
```math
     F_d(u)=\sum_{j=0}^{u-1}T(d+1-j)+v(d+1-u)-\binom v2 .
```
Each full row includes all smaller degrees at that last exponent. For the partial row the count at successive degrees is $`\min(v,1),\min(v,2),\ldots,\min(v,d+1-u)`$. With $`\binom v2=v(v-1)/2`$ for all integers the correct count is the maximum of $`F_d(u)`$ for $`0\le u\le d+1`$. In fact $`F_d(u+1)-F_d(u)=(d-u)(v-(d+1-u))`$. At a maximizing full-row count with $`v\ge0`$ we have $`F_{d+1}(u)-F_d(u)=(u+1)v\ge0`$. This proves the bound.

Since $`2\le q_2\le b<n/2`$, the sums on the right of (5) and (6) are maximized, for the corresponding convex functions of the parts, by the two parts $`p-4,2`$. Thus
```math
        s\ge4p-8,\qquad \sum_{l=0}^k x_l\le\binom{p-3}3+1 .
```
We already have $`p\ge15`$ by (8). The first $`4p-8`$ monomials at degree $`p`$ are four rows with the last six entries removed. Their divisors number
```math
  T(p+1)+T(p)+T(p-1)+T(p-2)-T(6)=2p^2-19.
```
Adding at least two more entries equal to $`s`$ beyond degree $`m`$ gives
```math
               2p^2+8p-35\le\binom{p-3}3+1,
       \qquad p^3-24p^2-p+156\ge0 .
```
Hence $`p\ge24`$. If $`b\ge3`$ use instead the parts $`p-5,3`$. These give $`s\ge5p-15`$ and upper bound $`\binom{p-4}3+4`$. Now the first five rows lose their last ten entries, so the sum through $`m`$ is at least
```math
       \sum_{j=0}^4 T(p+1-j)-T(10)=\frac{5p^2-5p}2-50 .
```
Adding $`2(5p-15)`$ and comparing with the upper bound gives $`p^3-30p^2+29p+384\ge0`$, thus $`p\ge29`$.

Finally let $`Q`$ be a nonzero relation of degree $`\alpha\le i`$, and put $`q=i+1-\alpha`$. The restriction of $`Q`$ belongs to $`U_{q-1}`$, so $`q\le q_1`$. If $`q>q_2`$ it is divisible on the general line by $`g_\lambda`$. The point images of all root components then lie on the surface of $`Q`$, so the factor is fixed by the incidence argument in §3. This forces $`b\ge20`$, giving $`\alpha\ge p-q_1=b+2\ge22`$.

If $`q\le q_2`$ we have $`\alpha\ge p-b`$. For $`b=2`$ this is at least 22 since $`p\ge24`$. For $`3\le b\le5`$ use $`p\ge29`$, and for $`b\ge6`$ use (8). In all cases $`\alpha\ge22`$. Since $`m\ge p\ge24`$, we also have $`e\ge48`$. This proves the theorem.
