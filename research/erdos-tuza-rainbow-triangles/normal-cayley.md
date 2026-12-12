# Two disjoint rainbow triangles in normal Cayley colorings

[Original problem](README.md) · [Integer certificate](signed-weights.json) · [Checker](check_signed.py) · [Issue 809](https://github.com/1337isnot1337/solved-conjectures/issues/809)

**Theorem.** Let $G$ be a finite group of order $6d+1$ with $d>0$. Give its nonidentity elements six colors, each used $d$ times. Suppose the coloring $c$ is invariant under inversion and conjugation. Color an edge $uv$ by $c(u^{-1}v)$. Then two vertex-disjoint triangles use all six colors between them.

This applies in particular to every balanced difference coloring of a finite abelian group. No automorphism permuting the colors is assumed. The general [Erdős–Tuza question](https://doi.org/10.1016/S0167-5060(08)70377-7) allows arbitrary balanced edge colorings. This result concerns $2K_3$, a separate case from [rainbow six-cycles](../erdos-pyber-tuza-rainbow-six-cycle/ALL-CAYLEY.md). See [Clemen and Wagner, introduction](https://arxiv.org/pdf/2303.15476#page=1) for the three original six-edge test graphs.

## Reduction to ten palettes

A palette is the set of three colors of a rainbow triangle. A fixed triangle and a left translate of another can meet for at most nine translating group elements, by solving for the multiplier at a shared vertex. The order is at least 13, since inversion has no nonidentity fixed point and $d$ is even. Hence two complementary palettes give the desired disjoint triangles.

Otherwise extend the palette family by choosing one member of every remaining complementary pair. The [three-group theorem, star exclusion and enumeration](README.md) leave just three maximal families up to color permutations. The [four-vertex certificate](four_vertex.py) excludes the family with sorted color frequencies $`(4,4,4,4,6,8)`$. The [five-vertex certificate](../erdos-pyber-tuza-rainbow-six-cycle/FIVE-VERTEX-PALETTE-CERTIFICATE.md) excludes the family with all six frequencies equal to five. It applies to finite bases by using the first differing digit of two independent infinite strings, as in the four-vertex proof. Thus all palettes are contained, after relabeling, in
```math
 \mathcal B=\{012,013,014,023,025,045,124,125,135,234\}.
```

We give a new obstruction to this last family. It needs no lower bound on the frequency of any particular palette.

## A uniform group model

Use sequences of independent uniform elements of $G$, with group operations taken coordinate by coordinate. Extend $c$ to a sequence by the color of its first nonidentity entry, and set the color of the identity sequence arbitrarily. It remains invariant under inversion and conjugation, and the color of a uniform sequence is now exactly uniform. All claims of uniformity and independence below hold on each finite initial segment by bijections and hence for the sequences.

Edges defined by this extended coloring still have palettes in $\mathcal B$. At the first coordinate where three sequences are not all equal, either the three entries are distinct and give a triangle in the base, or two entries agree and two edge colors coincide. Equal sequences in a triple cannot give three different colors.

Let $x,y,z$ be independent uniform sequences. Record the colors of the following nine entries, in slots numbered from zero to eight.
```math
 x,\quad y,\quad z,\quad xy,\quad xy^{-1},\quad
 yz,\quad yz^{-1},\quad xz,\quad xz^{-1}.
```
The ten triples of slots
```math
 013,\ 014,\ 027,\ 028,\ 125,\ 126,\qquad
 358,\ 367,\ 457,\ 468
```
are all subject to the palette restriction. The first six use two of the three variables and the identity, with one variable possibly inverted. The last four use the three variables, each possibly inverted. A pair of variables with the same inversion choice gives the quotient color and a pair with opposite choices gives the product color. Inversion and $c(ab)=c(ba)$ let us use either edge orientation and either order of factors.

Call a word of nine colors **allowed** if these ten triples each repeat a color or have palette in $\mathcal B$.

## Eleven zero-mean terms

For each key in the `balanced` part of the [integer tables](signed-weights.json), read the indicated slots in the given order. Permute the indices $0,1,2$ in the colors by the same permutation on $`(0,1,2)`$ and on $`(3,4,5)`$. Use the lexicographically least word so obtained as the table input. Missing coefficients mean zero. For example, key `01342` reads the colors of $x,y,xy,xy^{-1},z$.

The checker verifies that for **every** fixed prefix of input colors the six table values obtained by varying the final color sum to zero, with relabeling performed on the whole input each time. The last color is uniform independently of this prefix in every key.

* For `01342` and `01345`, condition on $x,y$. Both $z$ and $yz$ are uniform under this conditioning.
* For `3580` and `3584`, put $a=xy$ and $b=zy$. The variables $a,b,y$ are independent uniform. The first three colors are those of $a,b,ab^{-1}$, since $c(yz)=c(zy)$. The last slot is $ay^{-1}$ or $ay^{-2}$. Given $a,b$ it is uniform because squaring is a bijection in a finite group of odd order, with inverse the power $`(|G|+1)/2`$.
* For `012`, `035` and `037` the three entries are independent uniform by successively recovering the variables from the entries.
* For `056`, `345` and `356` use that $`(u,v)\mapsto(uv,uv^{-1})`$ is a bijection. Given $a=uv,b=uv^{-1}$ we recover $v$ by $v^2=b^{-1}a$, and then recover $u$. The variable outside that pair supplies an independent uniform entry.
* For `357` use $a=xy,b=zy$ again. Given $a,b$, the remaining entry is $xz=ay^{-1}by^{-1}$, which is uniform since $ba^{-1}xz=(by^{-1})^2$.

It follows that each of the eleven terms has expectation zero.

## A difference of triangle scores

The `triangles` table also minimizes over permutations of the three input slots, in addition to the common index permutation. Add its score on `013` and subtract its score on `358`. The two scores have the same law. Indeed the latter uses $a,b,ab^{-1}$ as above, and $b^{-1}$ has the same color as $b$ and is independent of $a$. The difference therefore has expectation zero.

## Checking strict positivity

Sum these terms over the 24 ways of permuting $x,y,z$ and then interchanging the two slots of any even number of their three pairs. These slot permutations preserve the distribution. Inverting a variable interchanges the product and quotient slots in the two pairs involving it. The permutations also preserve the ten constraints. The total score still has expectation zero.

The [standard-library checker](check_signed.py) gives **minimum 16 and maximum 78,936** on 23,894 allowed patterns after the following reductions.

1. Minimize the first three colors under permutations of the variables and the six common index permutations. The total score is unchanged and the palette family is preserved.
2. For each pair of variables choose product and quotient colors compatible with their two variable colors. Sort the two slots for the first and second pairs by interchanging an even number of pairs, leaving both possible orders for the third pair.
3. Test the remaining four constraints and sum the 24 integer scores.

This covers every orbit, allowing repetitions. The strict positive lower bound contradicts the zero expectation and proves the theorem.

## Reproduction and scope

From the repository root run the following commands with ordinary Python 3 and assertions enabled.

```sh
python3 research/erdos-tuza-rainbow-triangles/palettes.py
python3 research/erdos-tuza-rainbow-triangles/four_vertex.py
python3 research/erdos-pyber-tuza-rainbow-six-cycle/verify_five_palette_certificate.py
python3 research/erdos-tuza-rainbow-triangles/check_signed.py
```

Linear programming supplied the new coefficients. Only the integer data, checked identities and exhaustive score bound are used in the proof. In particular the conjugation hypothesis is used when reversing the order of two factors. This argument does not justify that step in arbitrary Cayley colorings.

Written computer-assisted partial result for [Erdős 811](https://www.erdosproblems.com/811), by Cinna Davis and GPT-6.3 Astra, 12 December 2026. No independent review or Lean verification claimed.
