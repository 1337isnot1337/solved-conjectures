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
