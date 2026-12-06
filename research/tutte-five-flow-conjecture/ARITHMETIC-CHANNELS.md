# Four-port tensor channels and the factor five

**Scope, November 29, 2026.** The four-boundary invariant tensor lattice has
three channels with unit pairing at five and one primitive channel of norm
20. Moreover, two nonzero nonnegative four-boundary tensors are orthogonal
only when they are proportional to one of three explicit complementary
pairs. This gives an exact local nonvanishing criterion. It does not show
that every bridgeless cubic graph has a nonzero closed contraction, or that
the first arithmetic residue in [FOURIER-LOOPS.md](FOURIER-LOOPS.md) survives.

## The integral four-boundary lattice

Use outward boundary values $`x_1,x_2,x_3,x_4\in\mathbb F_5^\times`$.
Define

```math
S(x)=\mathbf1[x_1+x_2+x_3+x_4=0],
\qquad
D_1(x)=\mathbf1[x_1+x_2=0]\mathbf1[x_3+x_4=0],
```

and let $`D_2,D_3`$ use the pairings $`13|24`$ and $`14|23`$.
These are also the regular-simplex tensors
$`S=\frac15\sum_a v_a^{\otimes4}`$ and the three products of metric tensors,
in the Fourier coordinates of the five-state standard representation.
The three-boundary tensor $`T`$ is $`\mathbf1[x_1+x_2+x_3=0]`$.

Every four-boundary graph tensor built from $`T`$ and nonzero edge labels
has an expansion

```math
X=bS+c_1D_1+c_2D_2+c_3D_3,
\qquad b,c_i\in\mathbb Z.
```

One can prove integrality directly by contraction-deletion on internal
edges. Joining two conservation tensors $`M_s,M_t`$, where
$`M_j=\mathbf1[x_1+\cdots+x_j=0]`$, gives
$`M_{s+t-2}-M_{s-1}\otimes M_{t-1}`$: the second term removes the zero
value of the joined edge. An internal loop contributes four. After all
internal edges are eliminated, the only nonzero partitions of four
boundary legs have block sizes four or two plus two, giving exactly the
four tensors above. A singleton block vanishes. The Gram determinant below
is nonzero, so the expansion is unique. This is the integral lattice of
four-boundary graph tensors, viewed inside its rational span.

Gluing two outward boundaries uses
$`\langle X,Y\rangle=\sum_x X(x)Y(-x)`$. All four basis tensors satisfy
$`X(-x)=X(x)`$. In the ordered basis $`D_1,D_2,D_3,S`$, the Gram matrix is

```math
G=
\begin{pmatrix}
16&4&4&16
\\4&16&4&16
\\4&4&16&16
\\16&16&16&52
\end{pmatrix},
\qquad \det G=69120=5\cdot13824.
```

Set

```math
R=S-\frac23(D_1+D_2+D_3).
```

Then $`\langle R,D_i\rangle=0`$ and $`\langle R,R\rangle=20`$.
The denominator three is a unit in $`\mathbb Z_{(5)}`$, the rational
numbers with denominator prime to five. The vector $`R`$ is primitive
in the localized lattice: its $`S`$ coefficient is one, and its value at
$`(a,a,a,2a)`$ is one for every nonzero $`a`$.

An orthogonal basis over $`\mathbb Z_{(5)}`$ is

```math
D_1-D_2,\quad D_1+D_2-2D_3,\quad D_1+D_2+D_3,\quad R,
```

with respective norms $`24,72,72,20`$. Its change-of-basis determinant
is a unit at five. Thus the Gram pairing has three unit factors and one
factor of valuation one. Modulo five, its radical is precisely the line
spanned by $`D_1+D_2+D_3+S`$.

Joining two copies of $`T`$ along one edge produces

```math
E_i=S-D_i
=R+\frac23(D_1+D_2+D_3)-D_i.
```

These tensors have $`\langle E_i,E_i\rangle=36`$ and
$`\langle E_i,E_j\rangle=24`$ for distinct indices.

## Complete classification of nonnegative orthogonal pairs

The tuples with nonzero $`S`$ have exactly the following types. Their
counts refer to each specified choice of index or pair of indices.

| Active pairings | Count | Value of $`X=bS+\sum_i c_iD_i`$ |
| --- | ---: | --- |
| None | 16 | $`b`$ |
| Only $`D_i`$ | 8 | $`b+c_i`$ |
| Exactly $`D_i,D_j`$ | 4 | $`b+c_i+c_j`$ |

For example, $`(a,a,a,2a)`$ has no active pairing. The first type consists
of three equal values and a fourth value twice the repeated value. The
second type uses all four nonzero field elements. The last type uses two
copies of each of an opposite pair. These exhaust the 52 tuples with
nonzero entries and zero sum.

Consequently $`X`$ is pointwise nonnegative exactly when

```math
b\ge0,\qquad b+c_i\ge0,\qquad b+c_i+c_j\ge0\quad(i\ne j).
```

For graph tensors the values are counts, so these inequalities always
hold. In particular, the coefficient $`b`$ itself counts extensions of
the generic boundary $`(a,a,a,2a)`$ and is nonnegative.

**Four-port nonvanishing lemma.** If $`X,Y`$ are nonzero tensors in this
span with nonnegative values, then $`\langle X,Y\rangle=0`$ if and only if,
for some $`i`$, they are positive scalar multiples of $`D_i`$ and $`E_i`$,
in either order.

**Proof.** Write $`b_X,b_Y`$ for their $`S`$ coefficients. If both are
positive, the generic boundary tuples give a positive summand in the
pairing. If both are zero, the inequalities give nonnegative $`D_i`$
coefficients, and every $`\langle D_i,D_j\rangle`$ is positive.

In the remaining case take $`b_X>0`$ and $`b_Y=0`$. Then $`Y`$ is a
nonzero nonnegative combination of the $`D_i`$. Choose an index $`i`$
whose coefficient is positive. On tuples with only $`D_i`$ active, zero
pairing forces $`b_X+c_i=0`$. On tuples with exactly $`D_i,D_j`$ active
it forces $`b_X+c_i+c_j=0`$, so $`c_j=0`$ for both $`j\ne i`$.
Thus $`X=b_X(S-D_i)`$. Since its value on tuples with only $`D_j`$
active is positive for $`j\ne i`$, the corresponding coefficients of
$`Y`$ must vanish. Hence $`Y`$ is a positive multiple of $`D_i`$.
Conversely, $`\langle D_i,S-D_i\rangle=16-16=0`$. This proves the lemma.

This reduces a four-edge gluing obstruction to three complementary pairs.
Both members are realizable by small graph fragments: $`D_i`$ by two
paired strands and $`E_i`$ by two vertices joined along one edge. Their
complementary gluing has a bridge. Excluding such tensor pairs for general
pieces of a bridgeless graph is an additional obligation; the local
classification does not supply that exclusion.

For the actual reversed-pole deletion, the [full four-port response](FULL-FOUR-PORT-RESPONSE.md) includes zero-port sectors that the bridge representative does not preserve. It also retains physical two-cut and deletion-criticality restrictions in an affine-cover formulation. A small-separator or finite-core consequence remains unproved.

## Relation to the arithmetic residue

Agol and Krushkal prove
$`F_G(0)\equiv3^{|E|}\mathrm{Pen}(G)^2\pmod5`$, where
$`\mathrm{Pen}(G)`$ is the signed Penrose three-edge-coloring count.
In particular this residue vanishes on snarks.
[Agol–Krushkal, §4](https://uva.theopenscholar.com/files/slava-krushkal/files/structure_of_the_flow.pdf).
Combining their result with $`P_G(5)=2^nF_G(5)`$ gives

```math
a_0(G)\equiv3^{n/2}\mathrm{Pen}(G)^2\pmod5.
```

Thus the first residue already reflects a known degenerate tensor channel.
The Gram lattice above identifies a primitive local channel whose pairing
costs one factor of five. It supplies a precise object for tracking later
digits, while providing no guarantee that those digits survive. The
18-vertex example in [the Fourier-loop analysis](FOURIER-LOOPS.md) has a
vanishing combined initial residue and a nonzero next digit. A universal
first-residue assertion is therefore false.

## The first six-port relation

At six ports there is a related exact identity. Write $`S_6`$ for the
total-sum-zero indicator. For a partition $`\pi`$ of the six ports, let
$`\chi_\pi`$ require the boundary sum in every block to vanish. Then,
on all nonzero boundary tuples over $`\mathbb F_5`$,

```math
24S_6=
6\sum_{\pi\text{ of type }2+4}\chi_\pi
+4\sum_{\pi\text{ of type }3+3}\chi_\pi
-5\sum_{\pi\text{ of type }2+2+2}\chi_\pi.
```

The three sums contain 15, 10 and 15 partitions, respectively.

**Proof.** Six positions cannot be assigned six distinct colors from a
set of five. Inclusion-exclusion on the partition lattice therefore gives
the identically zero coloring tensor

```math
\sum_\pi(-1)^{6-|\pi|}
       \prod_{B\in\pi}(|B|-1)!\,
       \mathbf1[\text{colors are constant on each block of }\pi]=0.
```

Fourier transform each color index and restrict every frequency to be
nonzero. Summing the common color of a block gives five times its
zero-sum indicator. Singleton blocks vanish. The surviving block types
are $`6,2+4,3+3,2+2+2`$, with respective coefficients
$`-600,150,100,-125`$. Dividing by 25 gives the displayed identity.

The relation isolates a negative pairing contribution carrying an explicit
factor five. Modulo five it disappears; higher arithmetic precision must
restore it. Also, every admissible six-port tuple activates a proper
zero-sum partition: this follows from the identity, since otherwise its
right-hand side would be nonpositive while its left-hand side is 24.
Thus the generic four-port boundary used to prove the local nonvanishing
lemma has no six-port counterpart.

This is an exact partition-space constraint, not an extra graph-realizability
condition. In particular, it is already satisfied by the disjoint-support
six-terminal witnesses in the [original cut analysis](README.md); by itself
it cannot remove that obstruction. Its purpose here is to identify the
channel that a higher-order contraction argument has to control.

The [exact checker](verify_arithmetic_channels.py) enumerates the 256
boundary tuples and verifies the Gram matrix, its radical and orthogonal
basis, the local two-vertex identity, and the boundary-type classification.
It also checks the six-port relation on all 4,096 nonzero tuples.
The proof of the nonvanishing lemma above applies to all nonnegative
tensors in the span; it is not inferred from finite examples.

```sh
python3 research/tutte-five-flow-conjecture/verify_arithmetic_channels.py
```
