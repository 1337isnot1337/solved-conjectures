# One determinant for the best agreement between two five-flow sections

Orient the two halves of every cut edge from shore $`A`$ to shore $`B`$. Write each nonzero current modulo five as an integer $`x_i\in[1,4]`$ in that orientation. A chosen baseline on each shore fixes its exact integer divergences at ordinary vertices. Write $`\mathcal X_A,\mathcal X_B`$ for the physical boundary traces obtainable with those divergences. Each section has a fixed total terminal current. Distinct totals prevent equality. Suppose the totals agree, put $`p`$ for the number of labels, and let $`r=\sum_i(x_i-1)`$. For the normalized four-pair and one-triple closure one has $`p=11`$, total 25 and $`r=14`$. [Residual corrections and the common total](A-SYNCHRONIZED-RESIDUAL-CUT-ON-BOTH-ELEVEN-PORT-SHORES.md).

There are two rank-$`r`$ matrices $`U,V`$, each with $`3p`$ columns on the same labeled slots, such that
```math
 r-\mathop{\rm rank}_{\mathbb F(t)}
    \bigl(U\mathop{\rm diag}(t_e)V^{\mathsf T}\bigr)
 = \min_{x\in\mathcal X_A,\,y\in\mathcal X_B}\frac12\sum_i|x_i-y_i|
 = \max_{S\subseteq[p]}\left(\min_{y\in\mathcal X_B}y(S)
                              -\max_{x\in\mathcal X_A}x(S)\right).       \tag{CM1}
```
Here $`x(S)=\sum_{i\in S}x_i`$, and the $`t_e`$ are independent indeterminates. A single $`14`$ by $`14`$ determinant detects gluing in the eleven-port sections. The rank gives the number of units of discrepancy that survive every change within those sections.


## A common set of slots for the two shores

Let $`E_i`$ consist of three labeled slots and let $`E`$ be their disjoint union. For a section with baseline $`x^0`$, write $`q_i^0=x_i^0-1`$. For a proposed trace put $`q_i=x_i-1`$. The residual arcs on an oriented edge of current $`a`$ have forward capacity $`4-a`$ and backward capacity $`a-1`$. On $`A`$ the leaf divergence is $`-x_i`$, so the required change of outward divergence is $`x_i^0-x_i=q_i^0-q_i`$. On $`B`$ the leaf divergence is $`+x_i`$. Reverse all residual arcs of this second network, so that its required outward divergence is again $`q_i^0-q_i`$. Ordinary vertices have residual divergence zero in both networks.

Split capacities into parallel unit arcs. At leaf $`i`$ add $`q_i^0`$ unit arcs from separate new sources to the leaf and one unit arc from the leaf to each slot of $`E_i`$. Given an $`r`$-element slot set $`X`$, route all source units to its elements. At the old leaf the resulting flow on the original residual arcs has outward divergence $`q_i^0-|X\cap E_i|`$. Conversely a residual correction with these divergences, together with the indicated new arcs, is a nonnegative integral flow and decomposes into paths and removable cycles. Source units retained at their own leaf use only the two new arcs. Consequently
```math
 X\text{ is routable}\quad\Longleftrightarrow\quad
      (1+|X\cap E_i|)_{i=1}^p\text{ is a trace in the section}.          \tag{CM2}
```
Every permutation of the three slots at one label preserves this family. It is nonempty because the baseline itself extends.

In the directed line graph of the unit arcs these routings are vertex-disjoint paths from the $`r`$ source arcs to the selected slot arcs. Give its directed adjacencies separate variables and let $`L`$ be the resulting adjacency matrix. The submatrix of $`(I-L)^{-1}`$ from the source arcs to all slot arcs is $`r`$ by $`3p`$. Jacobi's complementary-minor identity gives a nonzero maximal minor exactly for a routable set. A path family contributes its own distinct monomial to the complementary determinant by using the diagonal on unused vertices. Conversely a determinant term splits into paths and disjoint cycles. Each witness coefficient is a unit in characteristic five and in characteristic zero. [Directed-cycle and specialization argument TM1–TM2](TERMINAL-MATRICES-FOR-FIXED-INTEGER-FLOW-DIVERGENCES.md#simultaneous-nonvanishing-of-the-feasible-minors).

Choose a common field $`\mathbb F_{5^k}`$ of size greater than $`1+2^{3p}`$. The denominator times all nonzero maximal-minor numerators has degree in each arc variable at most $`1+\binom{3p}{r}`$. It has a nonzero value on this field grid. Use such a specialization separately for the two matrices, calling the results $`U,V`$. The same proof gives real specializations for the positive formula below. Their column matroids have precisely the bases CM2, and both have rank $`r`$. These statements include $`r=0`$, with the empty determinant equal to one.

## Generic rank and a physical maximizing set

Let $`m`$ be the maximum size of a common independent set of columns. For any $`k`$ selected rows in each matrix, Cauchy–Binet gives the corresponding minor of $`U\mathop{\rm diag}(t_e)V^{\mathsf T}`$ as a sum over $`k`$-element slot sets $`J`$. Its monomial $`\prod_{e\in J}t_e`$ has coefficient the product of the two selected $`J`$-minors. The monomials are distinct. Any common independent $`J`$ has a nonzero row minor on each side, and a nonzero coefficient conversely certifies independence in both matrices. The generic rank is therefore $`m`$.

Every common independent $`J`$ extends separately to bases on the two sides. Conversely the intersection of any two bases is common independent. Thus $`m`$ is the largest possible intersection size of two bases. For given traces $`x,y`$ the greatest such size is $`\sum_i\min(x_i-1,y_i-1)`$, realized by taking initial segments of the same three slots at every label. Because the totals agree, this proves the first equality of CM1.

Edmonds' matroid intersection theorem gives
```math
 m=\min_{J\subseteq E}\bigl(\rho_A(J)+\rho_B(E\setminus J)\bigr).        \tag{CM3}
```
The minimized function is submodular. Its minimizers are closed under union and invariant as a family under within-label slot permutations. Taking the union of every permuted copy of a minimizing set gives another minimizer $`J=\bigcup_{i\in S}E_i`$. On that set $`\rho_A(J)=\max_{x\in\mathcal X_A}\sum_{i\in S}(x_i-1)`$ since every independent set extends to a basis. The complementary rank on $`B`$ equals $`r-\min_{y\in\mathcal X_B}\sum_{i\in S}(y_i-1)`$. Substitution gives the other equality of CM1. [Edmonds, *Matroid Intersection*](https://www.sciencedirect.com/science/article/pii/S0167506008708173).

Each maximizing $`S`$ witnesses the entire discrepancy for every minimizing pair $`x,y`$. Indeed
```math
 \min_{y'}y'(S)-\max_{x'}x'(S)\ \le\ y(S)-x(S)
 \le\ \sum_i (y_i-x_i)_+=\tfrac12\sum_i|x_i-y_i|.
```
Equality forces both section extrema on $`S`$, with $`y_i\ge x_i`$ on $`S`$ and $`y_i\le x_i`$ outside it. A rank defect of one leaves exactly two mismatched ports, one unit in opposite directions.

## A positive contraction on physical boundary traces

For any finite families of sections take real representations $`U_h,V_j`$ as above. Pair sections only in equal-total groups. Give each slot $`e\in E_i`$ a separate independent phase $`\omega_e`$ uniform on the complex unit circle and set $`T_{ee}=\omega_e\sqrt{z_i}`$ for $`z_i\ge0`$. Then
```math
 \begin{split}
 \mathcal P(z)
 &=\sum_{h,j\,:\,r_h=r_j}
       \mathbb E_\omega\,|\det(U_h T V_j^{\mathsf T})|^2
 \\ &=\sum_{h,j\,:\,r_h=r_j}\ \sum_{|J|=r_h}
       |\det U_h[:,J]\det V_j[:,J]|^2
                      \prod_{i=1}^p z_i^{|J\cap E_i|}.                 \tag{CM4}
 \end{split}
```
Orthogonality of the independent slot phases deletes all cross terms between distinct slot subsets. Thus CM4 is a polynomial with nonnegative coefficients in the $`p`$ physical variables. Its coefficient at $`q`$ is positive exactly when the trace $`x_i=1+q_i`$ occurs on both shores in the supplied families. To include full boundary supports, choose one feasible baseline per realizable trace on each side. This needs at most $`4^p`$ baselines per shore. Every accepted gluing then produces a positive coefficient, including when different choices of slots represent the same physical trace.

There is also an exact finite-field test for the families. Give each section its own indeterminate $`u_h`$ or $`v_j`$ and sum $`u_hv_j\det(U_h\mathop{\rm diag}(t_e)V_j^{\mathsf T})`$ over the same equal-total pairs. Different section pairs and slot sets have different tagged monomials, so the polynomial is nonzero exactly when a physical trace is shared. Independent uniform field evaluations of the tags and slots have false-zero probability at most $`(3p+2)/|\mathbb F_{5^k}|`$ whenever the polynomial is nonzero, by the polynomial root bound. The exact generic identities require no random decisions.

For a smallest counterexample the two full families would give the identically zero polynomial in CM4. Showing that the graph forces a positive coefficient for at least one physical trace remains open.

## A quantitative bound from physical trace probabilities

Fix one pair of equal-total sections and real matrices of full row rank. Give all slots at label $`i`$ the same weight $`z_i`$, writing $`D(z)`$ for this diagonal matrix. Normalize
```math
 A(z)=\frac{\det(UD(z)U^{\mathsf T})}{\det(UU^{\mathsf T})},\qquad
 B(z)=\frac{\det(VD(z)V^{\mathsf T})}{\det(VV^{\mathsf T})}.           \tag{CM5}
```
By Cauchy–Binet, $`A,B`$ are probability generating polynomials of the physical trace exponents $`q_i=x_i-1`$. Every feasible trace has positive probability. Draw $`X,Y`$ independently from the two resulting laws on the physical currents. Put
```math
 \mathcal{C}=\inf_{z_1,\ldots,z_p>0} A(z)B(1/z).
```
Then
```math
       (5/16)^{p-1}\mathcal{C}\ \le\ \Pr[X=Y]\ \le\ \mathcal{C}.             \tag{CM6}
```
Two drawings that use different slots at a label still agree when their physical currents there are equal.

Both determinants in CM5 are real stable. If all $`z_i`$ have positive imaginary part, the imaginary part of $`UD(z)U^{\mathsf T}`$ is positive definite because $`U`$ has full row rank. The same holds for $`V`$. Each polynomial is homogeneous of degree $`r`$ and has degree at most three in every $`z_i`$. Thus
```math
       F(z)=A(z)\left(\prod_{i=1}^p z_i^3\right)B(1/z)
```
is a polynomial of total degree $`3p`$ and individual degrees at most six. It is real stable since all reciprocals of upper-half-plane arguments lie in the lower half-plane, where the real polynomial $`B`$ also has no zero. Its coefficient at $`z_1^3\cdots z_p^3`$ is exactly $`\Pr[X=Y]`$.

Set $`z_p=1`$. Stability is preserved by this real specialization, since the polynomial is nonzero at the all-ones vector. Homogeneity shows that the coefficient of $`z_1^3\cdots z_{p-1}^3`$ in the specialized polynomial is the same collision probability. Its capacity at the vector of threes is $`\mathcal{C}`$. Indeed $`A(z)B(1/z)`$ is invariant under common positive dilation, so fixing $`z_p=1`$ does not change its infimum. Apply the stable-polynomial inner product bound of Gurvits and Leake with degree bounds six, target exponents three and second polynomial $`\prod_{i<p}z_i^3`$. Their binomially normalized inner product is the desired coefficient divided by $`\binom63^{p-1}`$. The second polynomial has capacity one, and the factor in their lower bound is $`(3^3 3^3/6^6)^{p-1}`$. Multiplication gives $`(\binom63/64)^{p-1}=(5/16)^{p-1}`$. The upper bound follows because all coefficients of $`F`$ are nonnegative. For $`p=1`$ the common total fixes the entire trace and both sides equal one. [Gurvits and Leake, *Counting matchings via capacity-preserving operators*, Theorem 4.4](https://doi.org/10.1017/S0963548321000122).

If the physical means of $`X,Y`$ agree, Jensen's inequality applied to the exponential with coordinates $`\log z_i`$ gives $`A(z)B(1/z)\ge1`$, and equality holds at $`z=1`$. Thus the two independent section samples match with probability at least $`(5/16)^{10}`$ at eleven ports. For different means CM1 still gives
```math
     \delta\le \tfrac12\sum_i|\mathbb EX_i-\mathbb EY_i|,
     \qquad \delta=\min_{x,y}\tfrac12\sum_i|x_i-y_i|.
```
Indeed the mean gap on any subset dominates the respective difference of section extrema in CM1. As $`\delta`$ is an integer, a total absolute mean difference strictly below two guarantees a shared trace.

The collision estimate remains quantitative when the means differ. Set $`d=\frac12\sum_i|\mathbb EX_i-\mathbb EY_i|<1`$. The normalized stable polynomial $`F(z_1,\ldots,z_{p-1},1)`$ has gradient $`\alpha_i=3+\mathbb EX_i-\mathbb EY_i`$ at the all-ones vector. For the target $`\kappa_i=3`$, every subset discrepancy $`|\sum_{i\in S}(\alpha_i-\kappa_i)|`$ is at most $`d`$, because the mean differences sum to zero over all $`p`$ physical labels. The subset-gradient capacity bound of Gurvits, Klein and Leake gives $`\mathcal{C}\ge(1-d)^{p-1}`$. Combining it with CM6 yields
```math
                     \Pr[X=Y]\ge\left(\frac{5(1-d)}{16}\right)^{p-1}.
```
Their bound applies to this normalized nonhomogeneous specialization and supplies one factor of at least $`1-d`$ for each of the $`p-1`$ variables. [Gurvits, Klein and Leake, *From Trees to Polynomials and Back Again*, Corollaries 26–27](https://doi.org/10.4230/LIPIcs.ICALP.2024.79).

The factor $`5/16`$ is attained for two labels within this class of homogeneous determinant laws. Use $`U=V=[I_3\mid O]`$ with its two three-slot groups, where $`O`$ is an orthogonal three-by-three matrix with all entries nonzero. Its two-by-two minors are nonzero by the cofactor identity, so every three-slot set is a basis. This gives $`A=B=(z_1+z_2)^3/8`$. The means agree and the collision probability is $`\sum_{j=0}^3\binom3j^2/64=20/64`$. This example concerns the determinant-law estimate.

The same polynomials measure the defect when the capacity vanishes. Let $`(x,y)`$ be a nearest pair, and let $`c>0`$ be the product of its two probabilities. For $`T\ge0`$,
```math
       c\,e^{-\delta T}
       \ \le\ \inf_{1\le z_i\le e^T} A(z)B(1/z)
       \ \le\ e^{-\delta T}.                                            \tag{CM7}
```
The nearest-pair term gives the lower bound since the sum of its negative exponent magnitudes is $`\delta`$. For the upper bound take $`z_i=e^T`$ on a maximizing $`S`$ in CM1 and $`z_i=1`$ outside. Every sample pair has $`x(S)-y(S)\le-\delta`$. Thus the decay exponent of the rescaled positive contraction is exactly the integral discrepancy. CM5–CM7 apply to each pair of fixed sections separately. A common mean obtained by mixing different sections on each shore need not arise for any individual pair.
