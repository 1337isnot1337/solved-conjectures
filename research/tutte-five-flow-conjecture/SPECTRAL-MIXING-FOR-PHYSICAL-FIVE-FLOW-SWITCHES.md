# A spectral condition for a nonvanishing five-flow tensor

Take $`n\ge2`$ directed strands with $`n`$ input and $`n`$ output ports. A switch joins a newly inserted vertex on one strand to a newly inserted vertex on another by a physical edge. Suppose the switches have a common chronological order on the strands. All edge values must be nonzero in $`\mathbb F_5`$. We give a polynomial mixing bound that makes **every** pair of nonzero boundary words of equal total extend to an actual flow on the region. The rest of the graph is arbitrary. This is the physical transfer in (SW2), with the flow on the switch edge still required to be nonzero. [The physical switch relation](A-FINITE-FIVE-FLOW-CORE-FOR-A-FIXED-NUMBER-OF-TERNARY-SOURCES.md#compressing-the-actual-five-flow-transfer)

At a switch on $`i,j`$ choose uniformly from the ordered nonzero output pairs with the same sum and a different first coordinate. The difference of the first coordinates determines the nonzero edge current. For a total $`s`$ let $`\Omega_s`$ be the set of boundary words with that total, $`M_s=|\Omega_s|`$, and $`P`$ the product of the switch kernels. The matrix entry $`P(x,y)`$ is positive exactly when the indicated physical boundary assignment extends.

**Deterministic theorem.** Mark disjoint contiguous intervals of the switch word. In each interval choose a spanning tree on the $`n`$ strand labels all of whose edges occur in that interval. Write $`d`$ for its diameter. For each tree edge $`e`$ mark its last occurrence and every later occurrence of a switch sharing a label with $`e`$ in the interval. Put $`b`$ equal to the largest number of occurrences marked for one tree edge and $`h`$ equal to the largest number of tree edges marking one occurrence. Use the parameters of the respective intervals in the product
```math
 \eta=\prod_{\rm intervals}
       \left(1+\frac{5}{54n d b h}\right)^{-1/2}.                       \tag{MX1}
```
For all $`x,y\in\Omega_s`$,
```math
           |P(x,y)-1/M_s|\le(1-1/M_s)\eta.                             \tag{MX2}
```
In particular $`\eta\le1/(2\max_s M_s)`$ makes every admissible entry at least $`1/(2M_s)`$. Intervening switches can be arbitrary. In an interval listing the edges of a tree of maximum degree $`\Delta`$ once, $`b,h\le2\Delta-1`$. Thus $`O(n^2d\Delta^2)`$ such rounds suffice, uniformly in their orders and in the trees subject to these bounds.

**Random words.** For independent uniformly chosen strand pairs, with probability at least $`1-\delta`$ every entry on every total has this same lower bound after
```math
       t\ \ge\ \frac{6n}{5}\left(3n\log4+\log(20/\delta)\right)
       \qquad (0<\delta<1)                                               \tag{MX3}
```
switches. This is a probability about the switch word itself. Once it has the stated property, all the boundary prescriptions are realized on that single graph.

## The complete-graph variance inequality

Use uniform probability on $`\Omega_s`$. Let $`E_{ij}`$ be conditional expectation given all coordinates except $`i,j`$. It averages over their entire fixed-sum fiber. For every $`n,s`$ and real $`f`$,
```math
  \frac1{\binom n2}\sum_{i\lt j}\|(I-E_{ij})f\|^2
          \ \ge\ \frac{10}{9n}\,\mathop{\mathrm{Var}} f .              \tag{MX4}
```
The proof uses conditioning on one remaining coordinate, as in spectral-gap arguments for binary collision processes. The one-site correlations below are calculated for the four nonzero residues. [Caputo, *On the spectral gap of the Kac walk and other binary collision processes*](https://arxiv.org/abs/0807.3415)

Write $`\gamma_n`$ for the best common constant over all totals. We have $`\gamma_2=1`$. The number of length-$`k`$ words of sum $`a`$ is
```math
 Z_k(a)=\frac{4^k+\theta_a(-1)^k}{5},\qquad
 \theta_0=4,\quad\theta_{a\ne0}=-1 .
```
This follows by conditioning on the last letter or by the five additive characters. The conditional transition from $`x_i=a`$ to $`x_j=b`$ has probability $`Z_{n-2}(s-a-b)/Z_{n-1}(s-a)`$ for $`b\ne0`$. If $`s=a`$, its row is uniform. Otherwise it has one exceptional value at $`b=s-a`$. The absolute difference between that probability and any ordinary entry is $`5/|4^{n-1}+(-1)^{n-2}|`$. Consequently the total variation distance between any two rows is at most
```math
                      \rho_n=5/(4^{n-1}-1),\qquad n\ge3 .
```
The one-site transition is reversible for the common one-site marginal by exchangeability. Its eigenvalues on centered functions have absolute value at most $`\rho_n`$, since the row bound contracts the oscillation by that factor. In particular any two centered one-site functions on different coordinates have covariance at most $`\rho_n`$ times the product of their norms in absolute value.

Let $`P_i`$ be conditional expectation given coordinate $`i`$. On centered functions, $`\|\sum_i P_i\|\le1+(n-1)\rho_n`$. Indeed the synthesis map from a direct sum of centered one-site spaces adds the coordinate functions. The diagonal entries of its Gram are identities and each off-diagonal block has norm at most $`\rho_n`$. Its other Gram is $`\sum_iP_i`$. Condition on the $`i`$th coordinate, apply the inequality at size $`n-1`$ with the reduced total, and average in $`i`$. Each pair is omitted from exactly two of the conditional problems and has the correct overall weight. Therefore
```math
      \gamma_n\ge\gamma_{n-1}\frac{n-1}{n}(1-\rho_n).
```
For $`k\ge3`$, $`1/(4^{k-1}-1)\le(16/15)4^{1-k}`$, so $`\sum_{k\ge3}\rho_k\le4/9`$. The product of $`(1-\rho_k)`$ is at least one minus this sum. Iteration proves (MX4).

## Deterministic physical switches on a tree

Let $`Q_e=I-E_e`$. Interchanging the values on the two coordinates of $`e`$ is a unitary map $`U_e`$ that fixes the fiber average. Hence $`\|(I-U_e)f\|\le2\|Q_e f\|`$. For a pair whose path in the spanning tree has length $`\ell`$, move one endpoint next to the other by the first $`\ell-1`$ successive coordinate swaps. Conjugation transports the pair projection to the last tree edge. Telescoping the unitary product and applying Cauchy–Schwarz gives
```math
      \|Q_{ij}f\|^2\le4\ell\sum_{e\ \mathrm{on\ path}}\|Q_e f\|^2 .
```
These coordinate swaps compare quadratic forms; the actual switches still use the physical nonzero current. Averaging over all pairs in (MX4) gives
```math
          \sum_{e\in T}\|Q_e f\|^2\ge \frac{5}{18 n d}
                                          \,\mathop{\mathrm{Var}}f .     \tag{MX5}
```

In a fixed-sum pair fiber of size $`m\in\{3,4\}`$ the physical kernel $`K_e`$ equals one on the constants and $`-1/(m-1)`$ on their orthogonal complement. Set $`f_t=K_{e_t}f_{t-1}`$ in one marked interval and $`a_t=\|Q_{e_t}f_{t-1}\|`$. Then
```math
 \|f_{t-1}\|^2-\|f_t\|^2\ge\tfrac34 a_t^2,\qquad
 \|f_t-f_{t-1}\|\le\tfrac32 a_t,\qquad
 \|Q_{e_t} f_t\|\le\tfrac12 a_t .
```
After the last occurrence of a tree edge $`e`$, a disjoint switch commutes with $`Q_e`$ and cannot increase its norm. An intersecting switch increases it by at most $`3a_t/2`$. Thus at the end of the interval, $`\|Q_e f_{\rm end}\|\le(3/2)\sum_{t\ {\rm marked\ for}\ e}a_t`$. Cauchy–Schwarz for each edge and summation using the multiplicity $`h`$ show that the sum of squared final tree residuals is at most $`3bh(\|f_{\rm start}\|^2-\|f_{\rm end}\|^2)`$. Applying (MX5) to the final centered vector proves the interval factor in (MX1). Every switch is a contraction and preserves uniform measure. The whole forward transfer on probability columns has centered norm at most $`\eta`$. Pairing centered point masses gives (MX2), since on a space with counting measure the vector $`{\boldsymbol 1}_x-M_s^{-1}{\boldsymbol 1}`$ has squared norm $`1-1/M_s`$.

For uniformly and independently sampled switches, (MX4) gives conditional expected squared norm after one switch at most $`(1-5/(6n))`$ times the previous centered squared norm. Apply this to an orthonormal basis of the centered subspace. The expected squared Hilbert–Schmidt norm of the centered product is at most $`(M_s-1)e^{-5t/(6n)}`$. Markov's inequality bounds the probability of a centered operator norm above $`1/(2M_s)`$ by $`4M_s^3 e^{-5t/(6n)}`$. Summing over the five totals and using $`M_s\le4^n`$ gives (MX3).

## Three consecutive path sweeps already suffice

On any number of strands in a line, three complete sweeps of the neighboring pairs realize every same-total input and output. Each sweep visits the pairs once in monotone order, with either direction chosen independently on each sweep. Every normalized entry is at least $`3^{-3(n-1)}`$. Arbitrary other switches preceding or following these three sweeps preserve that entrywise lower bound, since their kernels are doubly stochastic.

For a boundary word use the prefix residues $`z_0=0,z_i=x_1+\cdots+x_i,z_n=s`$. Consecutive residues differ. A switch on strands $`i,i+1`$ updates just $`z_i`$. It may take any color other than its old color or the colors of its two neighbors. Let $`A_i,B_i`$ be the initial and final prefixes and let $`u_i,v_i`$ be their respective values after the first and second sweeps. Adjacent $`u`$'s and adjacent $`v`$'s must differ, and $`u_i\ne v_i`$. If the middle sweep goes left to right it also requires $`v_i\ne u_{i+1}`$. Thus the middle constraints form the square of a path in the order $`u_1,v_1,u_2,v_2,\ldots,u_{n-1},v_{n-1}`$. Reflect the spatial order for the other middle direction. This description includes the two-site path when $`n=2`$.

The first sweep excludes from the list for $`u_i`$ its own old color and the old color of the neighbor still ahead in that sweep. At the first site it also excludes the fixed adjacent boundary color behind it. The last sweep, read backwards from $`B`$, gives the same restrictions on the $`v_i`$ lists. These and the middle constraints enforce every switch and both fixed endpoint colors. Thus there are at least three colors per list except for at most two specified positions, each of which still has at least two colors.

Here is a list-coloring proof over $`\mathbb F_5`$ allowing the two shorter lists at *any* distinct positions $`p,q`$ of the square of a path of length $`k`$ in vertices. Reduce their sizes to two and the remaining lists to size three. For the graph polynomial $`F=\prod_{1\le j-i\le2}(X_j-X_i)`$, where both indices run along the path, the degree is $`2k-3`$. The sum of the list sizes minus one per vertex is $`2k-2`$. Choose one exponent below its size-minus-one bound by one, with every other exponent at that bound. We show the associated top-degree coefficient is nonzero by evaluating on a temporary grid from the three colors $`0,1,2`$.

If $`p,q`$ are distinct modulo three, reduce at $`p`$. Pin its color by a singleton there, and at $`q`$ take a two-element list containing the pinned color and just one other color. The remaining lists are the common three colors. There is exactly one proper grid coloring: on three colors a path-square coloring repeats its first three positions periodically, and two distinct residue-class colors determine it. This also works when $`k=2`$. If $`p,q`$ agree modulo three, choose a third position of different residue class and reduce there. At the two short positions exclude different colors, forcing the common residue to the remaining color. At the third position use that forced color and one other. Again there is exactly one proper grid coloring. By the coefficient formula from one-variable Lagrange interpolation, the coefficient with these exponents is the sum of $`F`$ over the grid weighted by reciprocal products of differences at each coordinate. Its unique nonzero summand proves the assertion. Applying the same formula to subsets of the actual lists with those grid sizes now gives a proper coloring. [Grid coefficient formula](https://doi.org/10.37236/481)

The coloring determines nonzero physical currents, and each selected update has probability at least one third. For $`n\ge3`$ two left-to-right sweeps can fail. Take initial prefixes starting $`(0,1,2,0)`$ and target prefixes starting $`(0,3,1,0)`$, extending identically by any proper continuation for larger $`n`$. The intermediate colors at the first two internal positions are both forced to four, since each excludes $`0,1,2,3`$. They would have to differ. Hence three is the sharp uniform sweep count.

## Replacing a region of an arbitrary graph

Suppose such a region occurs in a connected bridgeless cubic graph, with a nonempty exterior and the indicated $`2n`$ ports. Its internal graph is connected whenever its switches include a spanning tree. If (MX2) gives full support, contract the region and expand the resulting vertex into a cycle with one distinct port per cycle vertex. The quotient is bridgeless by contraction. Replacing its vertex with this cycle keeps it bridgeless: its new edges lie on the cycle, and the paths witnessing that the external edges lie on cycles can be routed through the new cycle. The new graph is cubic. Any nowhere-zero five-flow on it gives boundary words of the same total by conservation. The original region realizes those exact words, so the flow lifts with the entire exterior fixed. Thus a vertex-minimum cubic counterexample contains no such fully supported region with more than $`2n`$ internal vertices. This proves a physical reduction with unbounded numbers of strands and switches. The assertions supply no reason that every counterexample would contain the required sequence of connected intervals.

The [verifier](verify_switch_tensor_mixing.py) checks the one-site kernels, complete-graph variance inequalities, and full physical boundary transitions for short switch sweeps using exact arithmetic.
