# The Stanley–Iarrobino property in codimension four

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

This proves [Conjecture 10.10 of Migliore and Favacchio](https://reference-global.com/download/article/10.2478/aupcsm-2025-0002.pdf#page=38).

**Theorem.** Let $`A=S/I`$ be standard graded Artinian Gorenstein of socle degree $`e`$ over a field of characteristic zero, where $`S`$ is a polynomial ring in four variables and $`I_1=0`$. Write $`h_j=\dim A_j`$, $`h_{-1}=0`$, $`D_j=h_j-h_{j-1}`$ and $`m=\lfloor e/2\rfloor`$. Then $`D_0,\ldots,D_m`$ is the start of a Hilbert function of a standard graded algebra. In other words the Hilbert function of $`A`$ is an SI-sequence.

[Migliore, Nagel and Zanello, pp. 2 and 13](https://arxiv.org/pdf/math/0703901#page=2) ask the SI question and prove the property for $`h_4\le33`$. We use the recent [unimodality result](https://doi.org/10.5281/zenodo.25493846), specifically its [two-section theorem and lifting identity (3)](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/445650e66fc7b0d0820f1601bf4938e8b31c83d9/results/algebra-and-coding/r402-codimension-four-unimodality/supporting/codimension-four-gorenstein-unimodality-high-characteristic.md). We adapt the contraction and pencil arguments of [R401, §§2 and 4](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/445650e66fc7b0d0820f1601bf4938e8b31c83d9/results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md). The proof measures how a failure of Macaulay growth would affect the two kernels of a pencil. On a general line the equations would then have a large subsystem divisible by one binary form. Section 4 shows that this form comes from a fixed surface. Section 5 compares the pencil on the surface with multiplication on its polar algebra.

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
Suppose Macaulay growth fails from $`D_i`$ to $`D_{i+1}`$ for some $`i+1\le m`$, with $`i\ge1`$ since $`D_0=1,D_1=3`$. Write $`c=D_{i+1}-D_i`$. Necessarily $`c>0`$. Set $`B=A/LA`$, $`b_j=\dim B_j`$, $`k=e+1-i`$ and $`s=\dim(0:_A L)_{i-1}`$. Then
```math
       s=b_k,\qquad D_i=b_i-s,\qquad c=b_{i+1}-b_i-(b_{k-1}-b_k).
```
The first equality follows by the perfect socle pairing, the second by rank and nullity and the third by the same formulas at $`i+1`$. Since $`k>m`$, multiplication by $`M`$ onto $`B_k`$ is surjective. Consequently
```math
             c\le b_{i+1}-b_i\le\dim (A/(L,M))_{i+1}\le i+2.
```

For $`1\le c\le i+2`$ a failure requires
```math
                      t_i>T(p-1),\qquad p=i+2-c.                    \tag{1}
```
Indeed $`N_i-T(p-1)`$ equals $`\sum_{v=p}^{i+1} v`$, the first $`c`$ terms of $`i+1,i,\ldots,1,0`$. For $`c\le i`$ these are precisely the first terms of the degree-$`i`$ Macaulay expansion at that threshold. Increasing each binomial index and its upper argument by one adds $`c`$. For $`c=i+1,i+2`$ the threshold is $`N_i`$, whose permitted increase is $`i+2`$. The permitted increase is nondecreasing with the entry, as is also seen by adding successive monomials to a colex segment and counting extensions by their smallest variable or earlier variables.

For later use, a nonzero form $`P`$ of degree $`d\le i`$ gives
```math
     \dim (I:P)_{i-d}-\dim (I:P)_{i-d-1}\le N_{i-d}.              \tag{2}
```
This follows from unimodality of $`S/(I:P)`$, Gorenstein of socle degree $`e-d`$ if $`P\notin I`$, using $`i-d\le(e-d)/2`$. When $`P\in I`$ it is equality. Thus $`I_i`$ cannot have a common factor of degree $`d\ge c`$. Otherwise all of $`I_{i-1}`$ is divisible by the factor too, and (2) gives $`t_i\le N_{i-d}\le T(p-1)`$.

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
In fact with $`r=b_{k-1}-b_k\ge0`$ we have $`a+w\le p-r`$, since $`R_1U`$ is in the restriction of $`I_{i+1}`$, which has dimension at most $`i+2-c-r`$.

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
             s>T(p-1)-\sum_\nu T(q_\nu).                           \tag{5}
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

We will use two features of this argument. First, the orthogonality of the two moving kernels for a map $`L:X\to Y`$ holds for an arbitrary pencil of vector space maps. In the proof pair $`X`$ with $`Y^*`$ by $`\langle Lx,y^*\rangle`$ and use the transpose pencil for the second kernel. For multiplication in a graded algebra the same Taylor coefficient argument works on the algebra and on its graded dual. Second, the contraction argument works for any nonzero space of ternary forms of degree $`k`$, with a general direction $`M`$. The resulting ranks form a Hilbert function in at most three variables through $`k`$.

## 3. A long row on the general line

Put $`n=p-2`$ and $`b=n-q_1`$. Then $`1\le b`$ and $`\sum q_\nu\le n`$. A Hilbert function in three variables normalized by $`N_l`$ is nonincreasing. This follows for a monomial initial ideal by deleting a uniformly random letter from a uniformly random monomial of degree $`l+1`$. It gives a uniform monomial of degree $`l`$, and divisors of standard monomials are standard. As $`k\ge m+2`$ and $`m\ge i+1\ge p`$, we have
```math
       \sum_{l=0}^k x_l\ge \left(\frac{m+3}3+k-m\right)s
                           \ge\frac{n+7}3s .                       \tag{7}
```
If $`q_1\le n/2`$ then $`\sum q_\nu^2\le n^2/2`$ and $`\sum q_\nu^3\le n^3/4`$. Inequality (5) gives $`s>n^2/4`$, contradicting (6) and (7). In particular $`q_1>q_2`$. Concentrating the remaining sum into a single part gives
```math
  s>n+1+b(n-b),\qquad
  2(n+7)s\le n^3-n-3n b(n-b).
```
Hence $`n^2>5b(n-b)`$. Since $`n>2b`$, this implies $`n>3b`$. Put
```math
              q=q_1,\qquad \beta=\sum_{\nu\ge2}q_\nu,\qquad
              q>2b,\qquad \beta+r\le b.                          \tag{8}
```
The last inequality follows from the sharpened version of (3) and $`w\ge2`$. We shall also use the immediate consequence of (6) and the normalized Hilbert function bound
```math
                   s\le\frac{q^3+\beta^3}{2(k+3)} .              \tag{9}
```

On the line let $`g_\lambda`$ span the one-dimensional space $`U_{q-1}`$. It has degree $`d=i+1-q`$. From (3) and the inclusion of multiples,
```math
             U_j=g_\lambda R_{q-j-1}\quad(q_2\le j\lt q).
```
In particular $`U`$ contains $`g_\lambda R_{q-1}`$. The goal is to prove that $`g_\lambda`$ comes from one fixed degree-$`d`$ polynomial $`P`$ on projective three-space, and then use this $`P`$ to rule out (1).

## 4. Descent of the binary factor

Let $`V\subset S_{i-1}`$ consist of the forms whose restriction belongs to $`U_1`$ on a general line. This is a fixed linear space containing $`I_{i-1}`$. Equivalently impose the condition over the function field of the Grassmannian. We first show that a large part of $`W`$ lies in $`\bar V=V/I_{i-1}`$.

### 4.1. Multiplication on the first kernel

Set $`X=S_1/\langle L\rangle`$ and $`Z=S_1W\subset(0:_A L)_i`$. Multiplication by a general member of $`X`$ is injective on $`W`$ by the two-section theorem, and $`\dim Z\le b_{k-1}=s+r`$. Dualizing the multiplication map gives
```math
                         Z^*\subset W^*\otimes X^*.
```
For a general $`x\in X^*`$ let $`H_x=\{u\in W^*:u\otimes x\in Z^*\}`$. Let $`H`$ be the span of these spaces and $`G\subset Z^*`$ the span of their products with the corresponding $`x`$. Take these spans over a dense open set on which a rational basis of $`H_x`$ is defined. Write $`h=\dim H`$. Evaluation on a general member of $`X`$ maps $`Z^*`$ onto $`W^*`$ and sends $`G`$ into $`H`$. Consequently
```math
                         \dim G-h\le r .
```

We claim $`h\le\binom r2`$. If $`h>0`$, take a rational basis $`u_1(x),\ldots,u_t(x)`$ of $`H_x`$ on an affine chart of the parameter plane. Evaluate on all $`w\in W`$ to get the vector functions
```math
                     (u_1(x)(w),\dots,u_t(x)(w)).
```
Their linear span has dimension $`h`$, by its common kernel in $`W`$. Multiplying these vector functions by the three coordinates of $`x`$ gives a span of dimension $`\dim G`$, by the same argument on $`W\otimes X`$. Clearing a common denominator and homogenizing to one degree gives vector-valued polynomials. On the affine chart the three multipliers are $`1`$ and the two chart coordinates, so homogenization realizes exactly multiplication by the three variables.

A space of such homogeneous polynomials of dimension $`h`$ that grows by at most $`r`$ upon multiplication by the three variables has $`h\le\binom r2`$. To see this, take distinct leading terms of an echelon basis in a monomial order on the free module. Their multiples give a lower bound on the new dimension. In one component with $`u`$ monomials of some degree, multiplication by the three variables gives at least $`u+v`$ monomials, where $`v`$ is least with $`u\le\binom v2`$. This is Macaulay's theorem for the ideal generated by those monomials, or the degree comparison used in (1) applied to the complementary Hilbert entries. Summing over components proves the claim since $`\sum\binom{v_j}2\le\binom{\sum v_j}2`$.

Now $`W^\circ=H^\perp\subset W`$ has codimension at most $`\binom r2`$. For a general two-dimensional subspace $`Y\subset X`$ with annihilator spanned by $`x`$, the annihilator of $`YW`$ in $`Z^*`$ is exactly $`H_x\otimes x`$. Therefore $`XW^\circ\subset YW`$. Lift $`Y`$ by the two equations defining a general line in projective three-space, chosen independently of $`L`$. It follows that every lift of an element of $`W^\circ`$ belongs to $`V`$. Indeed its products by all linear forms restrict to elements of the restriction of $`I_i`$ on that line. This holds on a common dense open set, as can be checked on a basis.

Writing $`s_*=\dim(W\cap\bar V)`$, (5) and (8) now give
```math
 s_*\ge s-\binom r2>T(p-1)-T(q)-T(b)=qb+p-1.                   \tag{10}
```

### 4.2. A lower bound for the fixed space

The family $`W\cap\bar V`$ is the kernel of multiplication by $`L`$ on the fixed subspace $`\bar V`$. Apply the Taylor coefficient argument in §2 along a general pencil to this kernel. Since its span lies in $`\bar V`$, counting the coefficients themselves, including order zero, gives
```math
          \dim V\ge\sum_{l=0}^{k}\dim M^{k-l}(W\cap\bar V).
```
The entries on the right form a Hilbert function in at most three variables with last entry $`s_*`$.

Here is a useful form of Macaulay's bound. If a Hilbert function in at most three variables has value at least $`s_0`$ at degree $`m\ge p`$ and $`s_0\le N_p`$, then the sum through $`m`$ is at least the total number of monomials of degrees $`0,\ldots,p`$ dividing the first $`s_0`$ degree-$`p`$ monomials in colex order. We order first by increasing exponent of the last variable, then by increasing exponent of the middle variable.

For a fixed final degree $`d`$ this divisor bound is Macaulay's theorem applied backwards, since each lower shadow of a colex segment is again a colex segment. We verify monotonicity in $`d`$. The rows of the segment have capacities $`d+1,d,\ldots,1`$. For $`u`$ full rows followed by $`v=s_0-\sum_{j=0}^{u-1}(d+1-j)`$ entries, the total number of divisors is
```math
     F_d(u)=\sum_{j=0}^{u-1}T(d+1-j)+v(d+1-u)-\binom v2 .
```
Each full row includes all smaller degrees at that last exponent. For the partial row the count at successive degrees is $`\min(v,1),\min(v,2),\ldots,\min(v,d+1-u)`$. With $`\binom v2=v(v-1)/2`$ for all integers the correct count is the maximum of $`F_d(u)`$ for $`0\le u\le d+1`$. In fact $`F_d(u+1)-F_d(u)=(d-u)(v-(d+1-u))`$. At a maximizing full-row count with $`v\ge0`$ we have $`F_{d+1}(u)-F_d(u)=(u+1)v\ge0`$. This proves the bound.

Use this bound with final degree $`k`$ and comparison degree $`D=q+\lfloor(b-1)/2\rfloor\le k`$ in place of $`m,p`$. The first $`b`$ complete rows at degree $`D`$ have $`b(D+1)-\binom b2\le b(q+1)`$ entries, fewer than $`s_*`$ by (10). We conclude that
```math
                 \dim V\ge\sum_{j=0}^{b-1}T(D+1-j).             \tag{11}
```

### 4.3. Moving roots would make the fixed space too small

The equation $`g_\lambda`$ is rational up to scalar on the general line by elimination. Suppose a component of the reduced incidence of its roots dominates projective three-space. We use the incidence observation in [the two-section theorem, §2](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/445650e66fc7b0d0820f1601bf4938e8b31c83d9/results/algebra-and-coding/r402-codimension-four-unimodality/supporting/codimension-four-gorenstein-unimodality-high-characteristic.md). Over the open set of general lines the component has dimension four and finite fibres over the lines. Through a general point $`x`$ its fibre contains an open part of a curve of directions in the projective plane of lines through $`x`$. The directions in a general plane through $`x`$ form a line meeting this curve away from the finitely many excluded directions. Thus after adjoining a plane through the line, the incidence dominates point-plane flags. It also dominates line-plane flags, and is irreducible on this component since the added choice is a projective line. We can impose the generic conditions on the line in the plane while retaining dominance. For a general plane the roots from this component therefore sweep a dense subset of the plane.

Apply the lifting rule of §2 to $`V`$ with this plane as the first cut. The piece of index $`u`$ on the plane restricts on a general line of that plane into $`U_{u+1}`$, by definition of $`V`$ and the multiplication inclusion in that rule. Hence if $`u+1\ge q_2`$ every such restriction vanishes on the roots, and the piece on the plane is zero by density. For $`u+1\lt q_2`$ apply the lifting rule again on the plane. The piece of second index $`v`$ lies in $`U_{u+v+1}`$. Therefore
```math
 \dim V\le \sum_{l=1}^{q_2-1}\sum_\nu T((q_\nu-l)_+)
       \le\sum_{j=1}^{b-1} T(q-j)+\binom{b+1}3 .                 \tag{12}
```
For the short rows the last bound uses $`\sum_{\nu\ge2}q_\nu\le b`$. But even after subtracting $`\sum_{j=0}^{b-1}T(q-j)`$ from the right side of (11), the remainder is at least
```math
        b(D+1-q)(q-b+2)\ge b^2(q-b+2)/2>\binom{b+1}3 ,
```
since $`q>2b`$. This contradicts (12).

Thus the point image of each component has dimension two, since the fibre of lines through a point has dimension at most two. Each component is dense in the incidence of its irreducible surface with lines through points of the surface. General lines meet the surface transversely and different surfaces give disjoint sections. The multiplicity of a root is generically constant on each component. Multiplying the surface equations to those powers gives a fixed polynomial $`P`$ of degree $`d`$ restricting to $`g_\lambda`$ up to scalar.

## 5. The comparison on the fixed surface

Set $`C=S/(I:P)`$, $`D=A/(P)`$ and $`j=i-d=q-1`$. We allow $`C=0`$. Otherwise it is Gorenstein of socle degree $`e-d`$. For any quotient $`F`$ write $`B_F=F/LF`$.

### 5.1. The two kernels on the surface

In the ring $`S/(P)`$ let $`\mathcal I`$ be the image of $`I`$, and write $`\mathcal J`$ for its further image modulo $`L`$. Both generic cuts are nonzerodivisors at their respective steps on the hypersurface ring. On the final line, the space of forms of degree $`i-l`$ whose degree-$`l`$ multiples are in the image of $`U`$ is exactly the image of $`U_l`$. Indeed $`U`$ contains every degree-$`i`$ multiple of $`g_\lambda`$. The dimension of this space is $`a_l-(q-l)_+`$ since all multiples of $`g_\lambda`$ at degree $`i-l`$ belong to $`U_l`$. As in (4) we get
```math
       \dim(\mathcal J_i:M^u)
              \le \sum_{\nu\ge2} T((q_\nu-u)_+).                 \tag{13}
```
In particular $`\dim\mathcal J_i\le T(\beta)`$.

Put $`Z_D=(0:_D L)_{i-1}`$ and $`y_u=\dim M^u Z_D`$ for $`u\ge0`$. We claim
```math
                  \sum_{u\ge0} y_u\le\binom{\beta+1}3 .          \tag{14}
```
Use the pencil estimate of §2 for multiplication $`D_{i-1}\to D_i`$. The other kernel is $`(B_D)_i^*`$, and its contraction by $`M^u`$ has rank
```math
         \dim (S/(P,L))_{i-u}-\dim(\mathcal J_i:M^u).
```
The sum of the first terms over $`u=1,\ldots,i`$ is $`\dim(S/(P))_{i-1}`$. Counting the two orthogonal spans as in (6) therefore gives
```math
  \dim\mathcal I_{i-1}+\sum_{u\ge0}y_u
     \le\sum_{u=1}^i\dim(\mathcal J_i:M^u)
     \le\sum_{\nu\ge2}\binom{q_\nu+1}3 .
```
This proves (14).

### 5.2. Comparing the two quotients

Multiplication by $`P`$ identifies $`C`$ with the ideal $`PA`$, shifted in degree. Reduction modulo $`L`$ gives an exact sequence
```math
 Z_D\xrightarrow{\eta}(B_C)_j\xrightarrow{P}B_i\longrightarrow (B_D)_i\longrightarrow0.
```
Indeed lift $`z\in Z_D`$ to $`w\in A_{i-1}`$ and write $`Lw=Pu`$. Then $`u`$ is unique in $`C_j`$, and changing the lift changes $`u`$ by a multiple of $`L`$. Set $`\eta(z)=[u]`$. This describes precisely the kernel of the next map. Since $`\dim(B_D)_i=N_i-T(q)-\dim\mathcal J_i`$ and $`h_i-h_{i-1}=b_i-s`$,
```math
       t_i=T(q)+\dim\mathcal J_i+\delta,\qquad
       \delta=s-\dim(B_C)_j+\dim\eta(Z_D).                       \tag{15}
```

Let $`a_*=\lfloor\beta/3\rfloor`$ and choose another general linear form $`N`$ independently of $`L,M`$. On $`Z_D`$ the rank of $`N^{a_*}`$ is $`y_{a_*}`$. If $`N^{a_*}z=0`$ then in the above notation $`N^{a_*}w=Pv`$ for some $`v`$, hence $`N^{a_*}u=Lv`$ in $`C`$. Consequently
```math
 \delta\le s+y_{a_*}-
            \mathrm{rank}\big(N^{a_*}:(B_C)_j\to(B_C)_{j+a_*}\big).   \tag{16}
```

We lower bound that rank by passing part of $`W`$ into the dual of $`B_C`$. The space $`M^{a_*}W`$ has dimension at least $`sN_{k-a_*}/N_k`$ by the normalized contraction bound of §§2–3. Its image in $`D`$ has dimension at most $`y_{a_*}`$ since $`W`$ maps into $`Z_D`$. Division of $`M^{a_*}W\cap PA`$ by $`P`$ gives a subspace
```math
   V_C\subset(0:_C L)_{j-1+a_*},\qquad
   \dim V_C\ge s\,N_{k-a_*}/N_k-y_{a_*}.                       \tag{17}
```

We use an injectivity consequence of the two-section theorem. In any Gorenstein quotient $`F`$ of $`S`$ of socle degree $`f`$, a product of $`t`$ independently chosen general linear forms is injective on $`(0:_F L)_l`$ if $`t\le f-2l`$. To check each successive factor, pass to the polar quotient of $`F`$ by the product of the preceding $`v`$ factors, that is, quotient by the annihilator of this product. Multiplication by the product identifies that quotient with the product ideal up to shift. If nonzero it has socle degree $`f-v>2l`$. The two-section theorem, by the perfect pairing, excludes a nonzero element of degree $`l`$ killed by both $`L`$ and the next factor. They are jointly general over the preceding factors. This proves the assertion by induction, including the empty product.

Here $`k-j=e-2i+1+d`$ and $`d=i+1-q\ge\beta+1`$ by (3). We may take
```math
   t=k-j-2a_*\ge0,\qquad
   t\le (e-d)-2(j-1+a_*).
```
The product sends $`V_C`$ injectively into
```math
       (0:_C L)_{e-i-a_*}=(B_C)_{j+a_*}^* ,
```
using socle duality. In case $`C=0`$ both spaces are zero. We may choose the product before choosing $`N`$. Applying $`N^{a_*}`$ to this image as a space of ternary forms retains at least the fraction $`N_j/N_{j+a_*}`$ of its dimension by the same normalized contraction bound. This is precisely a restriction of the transpose of the map in (16). By (17),
```math
     \delta\le (1-\gamma)s+2y_{a_*},\qquad
     \gamma=\frac{N_{k-a_*}}{N_k}\frac{N_j}{N_{j+a_*}}.         \tag{18}
```

### 5.3. The contradiction

Since $`j+1=q`$ and $`k\ge q`$, each ratio in $`\gamma`$ is at least $`1-2a_*/q`$, by the product formula for $`N_l`$. As $`k\ge q+\beta`$, (9) gives
```math
 (1-\gamma)s
    \le \frac{2a_*}q\,\frac{q^3+\beta^3}{q+\beta}
    = \frac{2a_*}q(q^2-q\beta+\beta^2)
    \le 2a_*q-a_*\beta .
```
The last step uses $`q>2\beta`$. By monotonicity of the ranks $`y_u`$ and (14),
```math
          2y_{a_*}\le\frac{2}{a_*+1}\binom{\beta+1}3\le\beta^2 .
```
Thus $`\delta\le (2q-\beta)\beta/3+\beta^2\le q\beta`$. Substitution into (15) and use of (13) give
```math
           t_i\le T(q)+T(\beta)+q\beta=T(q+\beta)\le T(p-2).
```
This contradicts (1), proving the theorem.
