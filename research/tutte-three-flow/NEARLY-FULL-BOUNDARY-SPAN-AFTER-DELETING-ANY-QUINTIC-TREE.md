# The boundary span after deleting any quintic tree

Delete a connected induced tree of $`k\ge3`$ quintic vertices from a vertex-minimum four-edge-connected graph without a three-flow. Suppose the exterior $`H`$ is four-edge-connected. On its $`p=3k+2`$ sockets let $`V`$ be the balanced ternary space $`\sum_i x_i=0`$, and let $`U\subseteq V`$ be the linear span of the actual nowhere-zero exterior boundary rows. Then **$`U`$ has codimension at most one in $`V`$**. If it has codimension one, the additional equation has one of the two forms
```math
                x_a+x_b=0,\qquad x_a+x_b=x_c+x_d
```
with distinct sockets in each display. The span statement also holds after deleting any vertex set of size at least four, connected or disconnected, when at least eleven sockets remain and the exterior is four-edge-connected.

For the original tree, **at least $`5^{k-1}`$ of its $`5^k`$ restoring projective boundary rows belong to $`U`$**. The fraction of at least one fifth holds also for several disjoint quintic trees deleted simultaneously under the span hypotheses. This is independent of pentagons or the spectrum of an auxiliary operator. A row in the span may be a sum of several exterior rows. The missing positivity statement is that an actual exterior flow realizes at least one restoring row.

## Testing a proposed linear equation with one crossing edge

Write a functional as $`L(x)=\sum_i a_i x_i`$ with $`a_i\in\mathbb F_3`$. Adding the same constant to all coefficients leaves the functional on $`V`$ unchanged. Consider the nonempty classes of equal coefficients. Suppose at least two of their sizes differ from two. Choose two such classes as active, including all classes of size one or three. This is possible: at most two classes have these small sizes since $`p\ge11`$, and there are only three coefficients.

Construct a cap with one edge crossing between the two active classes. On each of its sides use one socket of that class, except when the class has size four, in which case use all four sockets and a quintic vertex. Thus the crossing component is a wire, a quintic star, or two adjacent quintic vertices. The number of unused sockets in each class is zero, a positive even number, or an odd number at least five. Use wires on even remainders. For an odd remainder use one quintic star and wire the rest. The cap has at most one quintic vertex for each coefficient class, hence at most three.

Every physical trace of this cap satisfies $`L(x)\ne0`$. Each monochromatic component has socket sum zero in its single coefficient class. In the crossing component the two class sums are opposite and nonzero, since they equal the current on its crossing edge up to sign. The two coefficients differ. This cap is smaller than any deleted set of at least four vertices. For a deleted three-vertex tree, $`p=11`$ and it is smaller as well. A quintic forest cap with $`v`$ internal vertices and $`b`$ components, counting wires, has $`p=3v+2b`$. At $`v=3`$ it would be connected, but the constructed crossing component has at most two vertices.

The capped graph is four-edge-connected: every cut splitting $`H`$ already has four edges there, and any nonempty shore contained in the new forest has quintic boundary at least five. A loop made by wiring two sockets at one exterior owner can be deleted and assigned a nonzero current afterward. Minimality supplies a flow. Its exterior trace witnesses that $`L`$ cannot vanish on $`U`$.

For an extra equation only one nonempty coefficient class can therefore have size different from two. Shift that unique large class to zero. Up to scalar the word of coefficients has either two positive coefficients on one pair or two positive and two negative coefficients on two disjoint pairs. This proves the claimed list of possible equations.

## At most one independent equation

The representatives just chosen are closed under linear combinations of two words followed by reduction of their coordinates modulo three. Indeed, the union of two supports has size at most eight, leaving at least three zero coordinates. In any admissible nonconstant word the only class with more than two members is the large class, so a sum that represents another equation already has the correct zero class. A sum representing the zero functional and having a zero coordinate is the zero word.

Two independent positive-pair words cannot both occur. Make their nonzero entries positive. Their sum has four positive entries if the pairs are disjoint, or has three nonzero entries if they overlap. Neither profile is allowed. Nor can a positive-pair word coexist with an independent four-entry word. Their sum has nonzero total coefficient sum and would be another independent positive-pair word, since a four-entry word has sum zero.

If the space of extra equations had dimension at least two, it would now contain a two-dimensional code all of whose nonzero words have weight four. Its four projective words contain sixteen nonzero coordinates counted with multiplicity. Each coordinate active somewhere in this subspace is nonzero in precisely three projective words, since its kernel has dimension one. Sixteen is not divisible by three. This proves the codimension bound.

## Counting restoring rows inside the physical span

A projective tree orientation is specified by its one minority incidence at each vertex. Choose each of the five incidences independently and uniformly. The majority signs are then fixed up to simultaneous reversal by propagating the opposite-incidence condition down the tree. This gives the stated $`5^k`$ equally weighted projective rows. For a forest use independent overall signs on the components before quotienting by global reversal.

Write $`X_i`$ for a socket sign. For any even set of marked sockets in a tree, select the unique subset of edges with exactly those terminal edges selected and an even number of selected incidences at each ordinary vertex. An internal edge is selected exactly when there is an odd number of marks on one side. If $`j`$ internal edges are selected and $`d_v\in\{0,2,4\}`$ incidences are selected at $`v`$, then
```math
       \mathbb E\prod_{i\text{ marked}}X_i=(-1)^j\prod_v(1-2d_v/5).
```
The two signs on any selected internal edge multiply to minus one. At each vertex the majority sign drops out, and the local product is negative exactly when the minority incidence is selected. Independence proves the formula. In a forest, a component with an odd number of marks has zero expectation by reversal; otherwise multiply the component expectations.

In particular $`|\mathbb E X_i X_j|\le1/5`$, and the bound improves to $`1/25`$ at different owners. A positive-pair equation therefore holds on at least $`2/5`$ of all restoring rows. For a four-entry equation, put $`e_{ij}=\mathbb E X_i X_j`$ and $`e_4=\mathbb E X_a X_b X_c X_d`$. Equality of the two ternary pair sums is equivalent to equality of the integer pair sums because the possibilities are $`-2,0,2`$. It occurs when both pairs are opposite or all four signs agree. The resulting probability is
```math
             \frac{3-e_{ab}-e_{cd}+e_{ac}+e_{ad}+e_{bc}+e_{bd}+3e_4}{8}.
```
If all four sockets have one owner, equality occurs precisely when its fifth incidence is the minority, with probability $`1/5`$. Otherwise at most three of the six pairs have a common owner, so the sum of the six absolute pair correlations is at most $`18/25`$. Also $`|e_4|\le3/25`$. In the parity subforest four terminal leaves can give at most one vertex of selected degree four. If there is one, there is also a selected degree-two vertex unless all four marks share its owner. Without a degree-four vertex there are at least two degree-two vertices, or a component with odd marks gives expectation zero. The probability in the display is thus at least $`(3-18/25-9/25)/8=6/25`$. This proves the uniform one-fifth bound.

## A full span with an empty original contraction

For $`k\ge3`$ the [three-vertex-connected exterior isolating the original tree](A-SINGLE-FAILED-RECONNECTION-FOR-AN-ARBITRARY-QUINTIC-TREE.md) has the entire balanced space as its span. Indeed its support contains every balanced row with zero current on any fixed internal edge of the tree. Such rows are independent balanced sign assignments on the two sides of the edge. Both sides have at least four sockets. On any set of $`m\ge4`$ sockets the balanced sign rows span the balanced space: put opposite signs on any two chosen coordinates, balance the remaining $`m-2`$ signs, and subtract the row with the two chosen signs exchanged. The resulting differences span the space. Independent reversal on the two sides shows that their product rows span the complete edge-zero hyperplane.

Two distinct internal tree edges give distinct hyperplanes and their sum spans $`V`$. Hence in this physical example all $`5^k`$ original restoring rows belong to the span and the original count is zero. Its cyclic three-cuts still distinguish it from the assumed four-edge-connected exterior.
