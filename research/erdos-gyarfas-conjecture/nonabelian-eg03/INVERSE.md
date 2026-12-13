# Solvable Cayley graphs with an inverse pair and an involution

12 December 2026, [#296](https://github.com/1337isnot1337/solved-conjectures/issues/296). Written candidate with exact finite checks. Author checks only, without independent review or Lean verification.

**Theorem.** Let $G$ be finite and solvable, let $x$ have order at least three and let $y$ be an involution. Every Cayley graph on $G$ containing the steps $`x,x^{-1},y`$ contains a simple cycle of length a power of two at least four and at most $`16|G|^\alpha`$, where $`\alpha=\log(32)/\log(48)`$.

Together with [the three-involution case](CAYLEY.md) this proves the assertion for all cubic Cayley graphs of finite solvable groups. This is the inverse pair and involution case (IT) of [Casafranca's classification of marks](https://doi.org/10.5281/zenodo.24642934), with no bound here on the derived length. We use [equal-arm transfer](CAYLEY.md#transferring-three-paths), which needs three internally disjoint paths in a quotient, and [the extension test](CAYLEY.md#a-finite-test-for-all-abelian-extensions-of-a-marked-quotient), which makes essential use of translations.

## Reduction to strips

Use right multiplication and pass to the generated subgroup. Commuting marks give a square. If some character to $C_2$ sends both marks to 1, the graph is a Haar graph over the kernel, with steps $`1,xy,x^{-1}y`$ after identification via $y$. Apply the [Haar theorem](SOLVABLE.md). We can therefore exclude this character even on quotients. As before, a $T_l$ consists of three simple paths of the same length $l$ with the same two distinct ends and no other intersections. A $T_l$ in a marked quotient, with $`l\in\{2,4,8,16,32\}`$, suffices by transfer.

Take a [nonabelian quotient of least order](SOLVABLE.md#a-nonabelian-quotient-of-least-order) and use the same letters for the images. In the central case the quotient modulo its center is elementary abelian of rank two, of characteristic two because $y$ is noncentral. This gives the excluded character. In the remaining case the quotient is

```math
 Q=F^+\rtimes C_n,\qquad (v,i)(w,j)=(v+z^i w,i+j)
```

where $z$ has order $n$ prime to the characteristic $p$ and generates the finite field $F$ over its prime field. Call the second coordinate the slot. A mark of nonzero slot can be made to have zero first coordinate by conjugation by a translation. The first coordinate of the other mark must then be nonzero, and can be scaled to one.

If $y$ is a translation then $p=2$ and $x$ generates the slot group. Use $x$ as the positive horizontal step. A $y$ step at slot $i$ adds $z^i$, where $z$ now denotes the multiplier of $x$. With field degree at least four, four consecutive slots have independent increments, and the four-toggle $T_{16}$ of [the binary case](cayley.py) applies. In degree three, $n=7$ and we may invert $x$ to have $`z^3=z+1`$. The seven increments are `1 2 4 3 6 7 5` in binary coordinates. They give a $T_8$ by `check_translation` in [the replay](inverse.py). In degree two the quotient is the 12-vertex case below. Degree one is impossible.

Otherwise $p$ is odd, $n=2k$ and $y$ has slot $k$. Write $i$ for the slot of $x$. We have $`\gcd(i,k)=1`$. If both are odd there is the excluded character. If $i=0$ then $k=1$ and the quotient is dihedral, handled separately below. Otherwise normalize $x$ to a pure multiplier $Z$ and $y$ to have translation one.

* If $i$ is even and $k$ odd, $Z$ has order $k$. Two horizontal cycles have respective multipliers $Z^j$ and $-Z^j$. Moving right multiplies by $x$ on both. From the first cycle a $y$ step crosses to the second at the same column $j$ and adds $Z^j$. Write $C(k)$ for this graph with its translation coordinates.
* If $i$ is odd and $k$ even, $Z$ has order $2k$. There is a single horizontal cycle of slots modulo $2k$, with $y$ adding $Z^j$ and jumping from $j$ to $j+k$. Write $M(k)$ for this graph. On the second half the jump has the opposite sign.

## Lifting past a dihedral quotient

In the remaining case $x$ projects to a rotation of odd order at least three and $y$ to a reflection. Let $N$ be the normal closure of $`(xy)^2`$ in $G$. The quotient by $N$ is $D_m$ of order $2m$ with $m\ge3$, since $y$ inverts $x$ there and this quotient still maps to the previous dihedral group. An even $m$ would give the excluded character. If $N=1$ there is a simple alternating square.

Otherwise quotient $G$ by a maximal proper $G$-normal subgroup inside $N$, retaining a nonzero elementary abelian irreducible layer $E$ of characteristic $p$. In this marked quotient put

```math
 w=(xy)^2\in E,\qquad u=x^m\in E,\qquad R=\mathrm{Ad}(x)|_E,\qquad B=\mathrm{Ad}(y)|_E .
```

We have $`w\ne0`$, $`R^m=B^2=I`$, $`BRB=R^{-1}`$, $RBw=w$ and $Ru=u$. Write $E$ additively, using juxtaposition in the ambient group. The relation $`yxy=x^{-1}w`$ gives the following two cases.

**Trivial rotation action.** If $R=I$, then $Bw=w$, so the line through $w$ is all of $E$ and $E$ is central. Conjugation of $x^m$ gives $2u=mw$. Hence $p$ is odd. Put $`x_0=x(-w/2)`$. Then $x_0$ has order $m$ and $y$ inverts it. Label slots by $`x_0^j`$ on top and $`x_0^jy`$ below, and sheets in units of $w/2$. Rungs preserve the sheet. Moving right on top by $x$ adds one, moving right below by $x^{-1}$ subtracts one. Denote this chart by $Z(m)$. For $m\ge9$, take eight consecutive columns, subtracting the column index from both sheet coordinates. The lower steps now all add $-2$ and the upper steps add zero. Use the alternating two-vector test in `ladder_cases` of [the Haar replay](solvable.py), setting both vectors equal to $-2$. Its possible comparisons are one vector or the sum of both, up to sign, all nonzero here.

**Nontrivial rotation action.** The fixed space of $R$ is invariant, so it is zero and $u=0$. The order $n$ of $R$ divides $m$ and is prime to $p$. Indeed the $p$-part of the rotation subgroup has nonzero fixed space by unipotence, and that space is invariant. Now $`\sum_{j=0}^{n-1}R^j=0`$, so $y$ inverts $x^n$ by the same relation. Its cyclic subgroup centralizes $E$ and intersects $E$ trivially since $x$ has order $m$ already modulo $E$. Quotient it out and replace $m$ by $n$.

Use representatives $x^j,x^jy$, putting the sheet coordinate on the left. Rungs and upper steps have zero shift. A lower right step by $x^{-1}$ adds $`-R^j w`$ since $`yx^{-1}=(-w)xy`$. Add $R^jh$ to the lower coordinate at $j$, where $`(R-I)h=w`$. This makes lower steps zero and rungs from above add $R^jh$. We obtain $C(n)$ with the scalar powers replaced by these vectors.

The $R$-span of $w$ is all of $E$ because $`Bw=R^{-1}w`$. Hence $h$ is also cyclic. Identify the module with $`\mathbb F_p[Z]/(f)`$ via $1\mapsto h$, where $f$ is the minimal polynomial of $R$. It is squarefree since $p$ does not divide $n$. Over a splitting field the eigenvalues form one orbit under Frobenius and inversion. Indeed any union of such orbits defines a kernel of a polynomial over the prime field stable under both $R$ and $B$. All eigenvalues therefore have the same order, necessarily $n$. Thus $f$ consists of one irreducible factor of $`\Phi_n`$ or the product of such a factor with its distinct monic reciprocal. This includes the possibility of characteristic two.

## Exact strip and finite checks

All remaining checks are in [inverse.py](inverse.py) with the explicit [word list](inverse.json). They verify the following assertions without a randomized step. The spanning and module arguments above are written mathematics.

### At least six columns

For $C(k)$ with $k\ge7$ and $M(k)$ with $k\ge6$, take the first six columns, avoiding horizontal wraparound on either rail. Subtract $Z^j$ from the lower sheet at column $j$. Lower right steps have increments $`(1-Z)Z^j`$, and all upper steps and rungs have zero increment. Multiplication by $1-Z$ is invertible, so we may use increments $Z^j$.

The six triples in `wide` specify the number of horizontal steps available, the starting column on top and three words of length 16. Signs denote horizontal directions and a vertical bar crosses. The test `ladder` checks the common ends even with independent formal increments. Each forbidden comparison of positions over the same slot is a nonzero integer polynomial $d(Z)$ given by the difference of the two coefficient lists. It suffices to find one triple for which no comparison vanishes at a chosen eigenvalue, since vanishing on the whole module would imply vanishing at that eigenvalue.

Here is the finite exclusion used in `exclude_common_root`. Remove powers of $Z$ and cyclotomic factors of orders at most six, which cannot vanish at the chosen element of order greater than six. Retain the integer contents and distinct other factors. For all triples to fail at a common scalar, some retained factor in each triple must vanish there. Include the primes dividing any content. For a remaining possibility, take a nonconstant factor $f$ from the first triple. For each other triple multiply the absolute resultants of $f$ with its retained factors. The characteristic must divide the gcd of those products. Every such gcd is positive. The combined prime list is $`2,3,5,7,11`$. In each characteristic the gcd of the six retained products, after removing all factors dividing $Z$ or some $`Z^j-1`$ with $1\le j\le6$, is constant. This proves the assertion over all finite fields.

### Short circumferences

For $C(3),C(5),M(2),M(4),Z(3),Z(5),Z(7)$ the words in `small` start at the first top slot in sheet zero. Here `x` in a word denotes a rung or jump, and the signs denote horizontal directions, interpreted using the chart, including the possible wraparound. Use order $d=k$ for $C(k)$, $d=2k$ for $M(k)$ and $d=1$ for $Z(k)$. The replay verifies equal ends and simplicity over $`\mathbb Z[Z]/(\Phi_d)`$. A collision modulo a factor in characteristic $p$ forces $p$ to divide the resultant of the corresponding same-slot difference with $`\Phi_d`$. Taking the gcd over triples of the products of those nonzero norms leaves finitely many primes per chart.

For each possible remaining prime the check enumerates the irreducible factors, also including distinct reciprocal pairs for $C(k)$. It skips primes dividing the order and characteristic two for $M(k)$ and $Z(k)$, excluded above. In addition to the initial words, 36 further triples in `residual` suffice except for the following cases.

* In $M(2)$ over the field of five elements the multipliers 2 and 3 are equivalent by inverting $x$.
* In $Z(3)$ the characteristic is three.

### The four small marked graphs

Use `a,b,c` for the actual steps $`x,x^{-1},y`$, respectively. The order of the three labels matters in the extension argument. In particular `a` goes left on the bottom rail of $Z(3)$ and adds one to the sheet on both rails. The field of four elements in the first two rows uses binary addition with toggle sequence `1 2 3` repeated along the slots.

| Marked graph | Vertices | Direct cycle word | Nonterminal lattices |
| --- | --- | --- | --- |
| `TETRA`, three slots | 12 | `aacaacbc` | 36 |
| `APLUS`, six slots | 24 | `aaacaaac` | 22 |
| `FOUR`, $M(2)$ with multiplier 2 modulo 5 | 20 | `aaaa` | 16 |
| `C33`, $Z(3)$ in characteristic 3 | 18 | `acacbcbc` | 36 |

If the marked group is $G$ itself the displayed simple cycle suffices. Otherwise take the intermediate extension by the nonzero abelianization of the kernel. Apply [the integer-lattice test](CAYLEY.md#a-finite-test-for-all-abelian-extensions-of-a-marked-quotient) to the listed words. The replay verifies the graph labels under translation to every root, the direct cycles and each collision branch. All leaves yield a $T_l$ as required or are impossible, with one allowed lattice in the first row.

That lattice is the kernel of parity of horizontal steps on closed walks. The checker gauges this parity to zero along the spanning tree and computes the kernel in chord coordinates. Since this lattice has index two, any proper kernel containing it equals it. Thus the actual intermediate quotient in this case is the two-sheeted lift that flips parity exactly on horizontal steps. The slot modulo three and this parity make a slot modulo six. The resulting labeled graph is `APLUS`, as also checked directly. Apply its row with respect to the original group, taking a further abelian layer if needed. There is no exception in that row. This completes the proof.

## Replay and scope

Run `python3 -B inverse.py` with Python 3.12 and SymPy 1.12 and assertions enabled, alongside the [Haar checks](solvable.py) and [three-involution checks](cayley.py). The tests verify word triples by checking endpoints and the $3l-1$ required distinct positions, or reach the same conclusion by integer comparisons. They do not check the written group-theoretic deductions.

See the [focused queries](cayley-queries.tsv), [earlier bibliography](SOURCES.md) and [comparison of prior results](CAYLEY.md#attribution-scope-and-replay). In particular this argument uses [Blair's equal-arm approach](https://github.com/derekblair/math-proofs/blob/07cd3e281292b9e13387a5982d4298a4bdfb8d5c/research/dossiers/doubled-square-odd-deck/eg-all-odd-bicayley-main.md). The bounded source search is not a priority determination. The proof leaves open the case of only inverse pairs and does not handle general nonsolvable Cayley graphs or arbitrary minimum-degree-three graphs.
