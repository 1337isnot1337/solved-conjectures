# A third current can force restoration at two marked edges

Let $`K`$ have at least three edges and a nowhere-zero $`\mathbb F_5`$-flow. Subdivide two distinct oriented edges $`f,g`$ and join their new vertices to form $`G`$. Write $`F_H`$ for the number of nowhere-zero $`\mathbb F_5`$-flows of $`H`$. Let $`\psi`$ be the multiplicative character of $`\mathbb F_5^*`$ with $`\psi(2)=i`$ and put $`\lambda=\psi^2`$. For every other oriented edge $`h`$ of $`K`$, form the sum over its ordinary flows

```math
 M_{f,g;h}=\sum_m\lambda(m_f)\psi(m_g)\psi(m_h).
```

**The number of restored flows satisfies**

```math
 F_G\ \ge\ \max_{h\ne f,g}\max\bigl\{
 |\mathop{\mathrm{Re}}M_{f,g;h}|,\ |\mathop{\mathrm{Im}}M_{f,g;h}|,
 |\mathop{\mathrm{Re}}M_{g,f;h}|,\ |\mathop{\mathrm{Im}}M_{g,f;h}|
 \bigr\}.
```

This applies to the prescribed pair in its original graph. In the cubic setting, if every nonordinary rank-one signing misses this pair and any of these moments is nonzero, the ordinary signing sectors together contribute at least the displayed bound. This last conclusion uses the [exhaustive signing-sector decomposition](ALL-SIGNING-SECTORS-FOR-RESTORING-AN-EDGE-BETWEEN-TWO-SUBDIVISIONS.md).

There is also a single test using all spectator edges. Take the ordinary flows on $`K`$ as coordinates and use the counting inner product. The vector $`m\mapsto\lambda(m_f)\psi(m_g)`$ has nonzero projection onto the span of $`m\mapsto\overline{\psi(m_h)}`$ over all spectators exactly when some $`M_{f,g;h}`$ is nonzero. In particular, for $`L=|E(K)|-2>0`$,

```math
 F_G^2\ge\frac{1}{2L}\sum_{h\ne f,g}|M_{f,g;h}|^2.
```

There is a more detailed necessity. Suppose $`F_G=0`$ and draw a uniform ordinary flow of $`K`$. The two marked currents are independent and uniform. For each $`h`$ there are two real constants $`u_h,v_h`$ such that **every odd real function** $`s`$ on the four nonzero residues satisfies

```math
 \mathbb E[s(m_h)\mid m_f=a,m_g=b]=u_hs(a)+v_hs(b).
```

The same constants work for all $`a,b,s`$. A violation anywhere in the old graph guarantees restoration. The example below passes [all four endpoint-star independence tests](A-ROOTED-DIPOLE-OBSTRUCTION-DESCENDS-THROUGH-TWO-AND-THREE-EDGE-CUTS.md) and violates this identity on an edge away from both marks.

## The two sectors of one six-port response

Open $`f,g,h`$ and denote the resulting boundary count by $`T`$. Take outward signs in tail–head order on each opened edge. Scaling puts the first entry at one. Requiring the last pair to close leaves two disjoint sectors

```math
 O(b,c)=(1,-1,b,-b,c,-c),\qquad
 N(x,b,c)=(1,x,b,-1-x-b,c,-c).
```

Here the first sector has 16 words. In the second, $`x\ne-1`$ and all entries are nonzero, giving 36 words. The second sector extends uniquely through the two new vertices and their joining edge. Consequently $`F_G=4\sum_N T(N)`$.

For a partition $`\pi`$ of the six positions let $`I_\pi`$ test zero total on each block. The exterior count is a real linear combination of these indicators. Indeed, expand the nonzero constraints on internal edges by inclusion–exclusion. On each surviving spanning subgraph the prescribed demands solve exactly when their sum vanishes on each component, and then the number of solutions is five to the power of its cycle rank. A singleton block gives zero on unit words, leaving 41 columns.

For the quantitative inequality, the following table gives twice a complex coefficient $`z(x,b,c)`$ on each $`N`$. Each vector lists the four choices of $`c`$ in the order $`1,2,3,4`$.

| $`x`$ | $`b`$ | $`2\mathop{\mathrm{Re}}z`$ | $`2\mathop{\mathrm{Im}}z`$ |
|---:|---:|:---|:---|
| 1 | 1 | −2, 2, −2, 2 | 2, 2, −2, −2 |
| 1 | 2 | 2, −2, 2, −2 | −2, −2, 2, 2 |
| 1 | 4 | 0, 0, 0, 0 | 0, 0, 0, 0 |
| 2 | 1 | 0, 0, 0, 0 | 0, 0, 0, 0 |
| 2 | 3 | 1, −1, 1, −1 | 0, 0, 0, 0 |
| 2 | 4 | −1, 1, −1, 1 | 0, 0, 0, 0 |
| 3 | 2 | 1, 1, −1, −1 | 0, 0, 0, 0 |
| 3 | 3 | 0, 0, 0, 0 | 0, 0, 0, 0 |
| 3 | 4 | −1, −1, 1, 1 | 0, 0, 0, 0 |

For each of the 41 partitions, direct substitution gives

```math
 \sum_{b,c}\psi(b)\psi(c) I_\pi(O(b,c))
 =\sum_{x,b,c} z(x,b,c) I_\pi(N(x,b,c)).
```

Both sides are linear in the column and hence agree on $`T`$. The moment is invariant under simultaneous scaling of all currents, so multiplying by four recovers its unnormalized value on the left. Each real and imaginary coefficient on the right has absolute value at most one. Nonnegativity of $`T`$ proves the asserted bound, also with the two marks exchanged.

## The complete one-edge marginal under failure

Let $`O,N`$ also denote the two incidence matrices on the partition columns, with 16 and 36 rows respectively. If restoration fails, each $`N`$-entry of the nonnegative count is zero. Thus the possible old data lie in $`O(\ker N)`$. Its dimension is six, whereas $`O`$ alone has rank 13. In unnormalized currents $`a,b,c`$ at $`f,g,h`$ a basis of the six functions is

```math
 1,\quad \mathbf{1}_{c=a},\quad \mathbf{1}_{c=-a},\quad
 \mathbf{1}_{c=b},\quad \mathbf{1}_{c=-b},\quad
 \mathop{\mathrm{Re}}\psi(b/a)\,\lambda(c/a).
```

For reproducibility the [exact verifier](verify_three_current_restoration.py) constructs every matrix entry as $`I_\pi(w)`$. Rational elimination gives $`\mathop{\mathrm{rank}}N=23`$ and rank 29 after adjoining the old rows. Evaluating the six displayed functions on $`a=1`$ gives six independent rows whose rank stays six after adjoining all vectors $`Ov`$ from a rational nullspace basis for $`N`$. This identifies the linear space. Physical count vectors in it must additionally be nonnegative.

Summing the basis over $`c`$ gives a constant independent of $`a,b`$. Since $`F_K>0`$, the normalizing count for each pair is $`F_K/16`$. Multiplication by any odd $`s(c)`$ before summation kills the constant and the last term. The four indicators yield the regression formula with the two differences of coefficients divided by the common normalizing count. For cubic $`K`$ the identity also applies to the signing defined by the odd representatives in $`\{-3,-1,1,3\}`$. At a vertex its conditional mean is the sum of the three oriented conditional means divided by five.

## An actual graph passing all endpoint tests

Use a two-port cell obtained from a cubic graph with ordered input and output edges by deleting the input edge. Insert the cell in place of an oriented wire, joining its old tail to the cell input's head and its old head to the cell input's tail. Under ordinary closure the input current of the cell's original graph equals the old wire current. The output edge remains available for a further insertion.

Start with two vertices joined by three edges oriented in parallel. Leave the third wire $`h`$ alone. In the first insert a $`K_4`$ cell with input $`01`$ and opposite output $`23`$. In the second insert the six-vertex triangular prism with edges

```math
 02,\ 03,\ 13,\ 04,\ 14,\ 24,\ 15,\ 25,\ 35,
```

input $`02`$ and output $`13`$. Orient all cell edges in increasing order. Replace the output edge in each arm by a further $`K_4`$ cell with input $`01`$, and mark its edge $`02`$. The result is a simple cubic graph on 20 vertices. The two marks and $`h`$ are pairwise vertex-disjoint.

For input one, the two first cells have output counts $`(2,1,1,2)`$ and $`(4,3,3,2)`$ on $`1,2,3,4`$, respectively. The former has zero odd-character transform, and the latter has zero quadratic-character transform. Closing the three central wires and enumerating ordinary cell flows gives $`F_K=31{,}104`$. At each of the four marked endpoints, **all 48 combinations of an ordered conserving star and the opposite marked current occur exactly 648 times**. Yet on the untouched wire

```math
 M_{f,g;h}=64+128i.
```

Thus at least 128 flows restore this pair. As an independent count, opening the input and output edges of each cell and joining the two four-port tables in each arm gives $`F_G=23{,}040`$. Both enumerations are in the verifier.

For a putative minimum obstruction these identities must hold on every spectator of every smoothed child. The argument does not force a nonzero mixed moment for an arbitrary child; ruling out simultaneous satisfaction by all its ordinary flows remains open.
