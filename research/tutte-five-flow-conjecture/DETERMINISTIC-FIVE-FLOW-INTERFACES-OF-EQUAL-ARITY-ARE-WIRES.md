# Deterministic five-flow interfaces of equal arity are wires

Let $`F`$ be the nonzero counting tensor of a graph fragment on nonzero $`\mathbb F_5`$ currents at its labelled ports. Designate $`t`$ input and $`r`$ output ports. Suppose every fixed input word has at most one possible output word. Then $`r\le t`$. **If $`r=t`$, the whole response is a positive constant times a permutation of $`t`$ ordinary wires.** In particular the number of internal extensions is the same at every realizable boundary word.

This has a consequence for a smallest five-flow counterexample. A connected internally bridgeless fragment satisfying the equal-arity determinacy condition with $`r=t\ge2`$ has a bridgeless nonflowable cubic closure using only two additional vertices, when all its native vertices are cubic. More generally, without the equality assumption, a two-copy closure uses $`2|V(H)|+2`$ vertices.

## The transposition and the output Gram matrix

Let $`V`$ be the standard four-dimensional representation of $`S_5`$ in the orthonormal Fourier basis on the four nonzero frequencies. Every physical $`k`$-port count is in $`(V^{\otimes k})^{S_5}`$. Inclusion-exclusion on internal zero edges writes it as a sum of products of zero-sum conditions on blocks of ports. In potential coordinates each block sums over one common color. Simultaneous permutation of the five colors therefore fixes each block tensor. For $`\zeta=\exp(2\pi i/5)`$ the transposition of potential colors zero and one acts by a unitary matrix
```math
 U_{ab}=\delta_{ab}-(1-\zeta^{-a})(1-\zeta^b)/5,\qquad 1\le a,b\le4 .
```
Its entries are all nonzero. Reversing the signs on one set of ports identifies the action on those ports with its dual, since opposite Fourier frequencies are conjugate. [Partition invariance and the seven-port output Gram argument](CONNECTED-SEVEN-PORT.md#a-deterministic-shore-gives-a-mirror-counterexample).

Let $`M_{y,x}`$ count flows with physical outward words $`x,-y`$ on inputs and outputs. Then $`M`$ intertwines the two tensor powers of the color action. Its Gram matrix $`MM^*`$ commutes with $`U^{\otimes r}`$. Determinacy gives a diagonal Gram matrix. A diagonal matrix commuting with an entrywise nonzero matrix is scalar, so $`MM^*=cI`$ with $`c>0`$. Every one of the $`4^r`$ possible output words occurs. Distinct outputs use disjoint input sets, which proves $`r\le t`$.

For equal arities, every output row and input column has exactly one positive entry, necessarily $`\sqrt c`$. Thus $`M=\sqrt c\,P`$ for a permutation matrix $`P`$ commuting with $`U^{\otimes t}`$. We now identify that permutation.

## The port coordinates of the permutation

Set
```math
  \mu=(5+\sqrt5)/10,\quad \nu=(5-\sqrt5)/10,\quad
  \phi=(1+\sqrt5)/2 .
```
In $`\mathbb R^2`$ with bilinear form $`J=\mathrm{diag}(1,-1)`$ put $`p(\pm1)=\pm e_1`$ and $`p(\pm2)=\pm e_2`$. Directly from the transposition matrix,
```math
 |U_{ab}|=5^{-1/2}\phi^{\,p(a)^T Jp(b)} .
```
For equal magnitudes the diagonal and opposite-sign entries have moduli $`\mu,\nu`$ in one order for magnitude one and the other order for magnitude two. Entries between the two magnitudes have modulus $`5^{-1/2}`$.

Represent a word $`x`$ by the concatenated vector $`p(x)`$ with the direct sum of $`t`$ copies of $`J`$. Since $`P`$ preserves the moduli of the entries of $`U^{\otimes t}`$, its permutation of words preserves every bilinear product of these vectors. The vectors span $`\mathbb R^{2t}`$ by varying one coordinate while holding the others fixed. Their form is nondegenerate. The permutation therefore extends uniquely to a linear isometry: every relation of word vectors, after transformation, pairs to zero with the transformed spanning set and remains zero.

Make the coordinate change $`e_1\mapsto(1,1)`$, $`e_2\mapsto(1,-1)`$ on each port. The word vectors are now exactly all vertices of the $`2t`$-dimensional cube. A linear automorphism preserving that cube permutes its coordinate axes with signs, since it permutes the edges incident to a vertex and these are the coordinate directions of equal length. The matrix of the bilinear form in the new coordinates has off-diagonal nonzero entries only between the two axes of each port, with precisely one partner for each axis. The signed permutation must preserve these pairs. Hence, after one port permutation, $`P`$ applies a unary bijection $`h_i`$ to the nonzero residue in each coordinate.

Conservation requires $`\sum_i h_i(x_i)=\sum_i x_i`$ for every input word. Varying one coordinate shows $`h_i(a)-a`$ is constant in $`a`$. Only the zero translation preserves $`\mathbb F_5^\times`$. Thus every $`h_i`$ is the identity, proving the wire classification.

## Physical closures

For $`r=t\ge2`$ take two distinct matched input-output pairs. Attach the two ports of the first pair to one new cubic vertex and the two of the second pair to another, and join the new vertices. Close each other matched pair by a wire. If $`H`$ is connected and internally bridgeless, every new edge is on a cycle through one or two of the attaching vertices and a path in $`H`$. Old edges remain on cycles. However the two currents offered at the first new vertex must cancel, so the joining edge would have current zero. This proves the one-copy obstruction.

For arbitrary $`t,r\ge1`$ with $`r\ge2`$, join two copies of $`H`$ along their $`t`$ corresponding inputs. Changing all flow signs on one side gives the output tensor $`MM^*=cI`$, with the opposite sign convention on the two output banks. Apply the same two-vertex closure to this set of $`r`$ wires. The new graph is bridgeless. Each copy of $`H`$ is internally bridgeless, and after shrinking each copy to a vertex the two copies have at least one direct input link and two further routes through the two new vertices. Every added edge is on a cycle in this quotient, which expands to a cycle using connecting paths inside the copies.

Consequently, in a smallest cubic counterexample of order $`n`$, whenever a connected internally bridgeless nonzero-response fragment has at least three ports and $`2|V(H)|+2<n`$, **every choice of two output ports admits two realizations agreeing on all remaining ports and differing on the two chosen ports**. For a balanced partition into equal groups of size at least two, $`|V(H)|+2<n`$ suffices for such ambiguity on the output group. With zero response the same closures are already nonflowable. These statements concern the full physical boundary tensor; conditioning it on a prescribed current can destroy the color invariance used in the proof.

## An exponential bound on the fraction at any projective word

For every $`k\ge1`$ and nonzero physical $`k`$-port tensor, the fraction of its total mass at any one projective word is at most
```math
                 \kappa_k=\mu^k+\nu^k+2\cdot5^{-k/2} .
```
In particular its support has at least $`1/\kappa_k`$ distinct projective words. A fragment extending every conserved word except for $`L`$ projective words retains at least $`1-L\kappa_k`$ of any exterior's flow mass. If $`L\kappa_k<1`$, gluing it to any exterior with a nonzero response gives a five-flow. This estimate applies without a determinacy assumption.

Indeed $`F=U^{\otimes k}F`$. Fix words $`x,y`$. In the preceding modulus formula sum the bilinear exponents over the coordinates where $`x_i`$ and $`y_i`$ have the same magnitude, calling the sum $`a`$. Upon replacing $`y`$ by $`2y`$ the other coordinates contribute a sum $`b`$. Thus $`|a|+|b|\le k`$ and the four scalar multiples of $`y`$ have combined entry modulus
```math
 \sum_{\lambda\in\mathbb F_5^\times}
      \left|(U^{\otimes k})_{x,\lambda y}\right|
 =5^{-k/2}\bigl(\phi^a+\phi^{-a}+\phi^b+\phi^{-b}\bigr)\le \kappa_k .
```
The final inequality follows by convexity on the triangle $`|a|,|b|\ge0`$, $`|a|+|b|\le k`$, with maximum at $`(k,0)`$ or $`(0,k)`$. The count $`F`$ is nonnegative and constant on scalar orbits. Group the triangle inequality for $`F(x)`$ by those orbits and multiply by four to obtain the projective mass inequality.

No physical fragment can accept exactly one prescribed projective word on three or more ports. In fact $`\kappa_3<1`$ and $`\kappa_k`$ decreases with $`k`$. This rules out an exact graph gadget which tests an arbitrary single projective state, even when its order is unlimited. Two complementary exterior supports can still be disjoint when each has many words; the mass lower bound alone does not prove the general conjecture.

## Marginals and simultaneous local conditions

Let $`I`$ be any specified set of $`s\ge1`$ ports in a physical nonnegative response. Sum freely over the other currents to form $`F_I`$. The fraction of the original mass at a prescribed projective word on $`I`$ is at most $`\kappa_s`$, independent of the total number of ports.

To see this, the contraction on each forgotten port is the all-ones covector on the four nonzero frequencies. In potential coordinates it takes values proportional to $`(4,-1,-1,-1,-1)`$ by character orthogonality, with the exceptional value at potential color zero. Thus $`F_I`$ remains invariant under simultaneous potential-color permutations fixing zero. The transposition of colors one and two belongs to that stabilizer and is conjugate to the transposition of zero and one by translation of the potential colors. In Fourier coordinates this conjugation multiplies each matrix entry by a unit phase. Its coefficient moduli are exactly those in the preceding proof. Simultaneous scaling of the currents also preserves the marginal, since it permutes the currents being summed. The projective estimate applies even when the currents on $`I`$ alone have nonzero sum.

For each of any number of specified port sets $`I_j`$, exclude $`L_j`$ projective words. The fraction of all exterior flows that avoid every exclusion is at least
```math
                1-\sum_j L_j\kappa_{|I_j|}.
```
This is the union bound applied to the single original counting measure, so the port sets may overlap. Whenever the sum is below one there is a simultaneous admissible exterior flow. If the local conditions suffice for extending the chosen currents across attached fragments, every retained exterior flow admits that extension.
