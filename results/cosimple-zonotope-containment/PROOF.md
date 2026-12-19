# Cosimple zonotopes need not contain a strong lonely runner zonotope

[Sources and proof audit](AUDIT.md) · [Finite example check](check.py) · [Issue 1924](https://github.com/1337isnot1337/solved-conjectures/issues/1924)

**Theorem.** There is a cosimple lattice zonotope of dimension 36 with 38 generators such that every full-dimensional cosimple lattice zonotope contained in it, even up to translation, has the same nonzero generators up to signs and order. In particular it contains no strong lonely runner zonotope of dimension 36. More generally, for each $k\ge2$ there are such examples in arbitrarily large dimensions $d$ with $d+k$ generators.

This answers [Blanco, Criado and Santos, Question 1.17](https://arxiv.org/abs/2603.24784v4) in the negative. We use the point configuration of their Corollary 4.10 for the first example. Their obstruction concerns minors obtained by deletion and diagonal operations. The main step below forces a completely arbitrary lattice containment to come from grouping signed generators.

## Definitions and construction

For a spanning list $U=(u_1,\ldots,u_n)$ of lattice vectors in dimension $d$ write

```math
 Z[U]=\sum_{i=1}^n[0,u_i].
```

We use the definitions of Blanco, Criado and Santos. The list is **cosimple** if it has a real linear dependence with all coefficients nonzero and of pairwise distinct absolute values. A lattice zonotope is cosimple if its reduced generating list is cosimple, where parallel segments are combined. A **strong lonely runner zonotope** has $d+1$ generators whose $d$-rowed maximal minors are nonzero with distinct absolute values. These generators are cosimple by the signed cofactor dependence. We allow arbitrary translations throughout.

Let $k\ge2$. Take the integer box

```math
 B=\prod_{i=1}^k([-a_i,a_i]\cap\mathbb Z),
 \qquad a_i\ge3,\qquad \max_i a_i\ge4,
```

with integer half-sides. Choose one representative from each pair $`\{x,-x\}`$ of nonzero points of $B$, taking the one with first nonzero coordinate positive. Call the set $S$, and put $n=|S|$. Write $A$ for the $n$ by $k$ matrix with rows $x\in S$. With $e_x$ the coordinate vectors indexed by $S$, take

```math
 \Lambda=\mathbb Z^S/A\mathbb Z^k,\qquad
 u_x=e_x\bmod A\mathbb Z^k,\qquad U=(u_x)_{x\in S}.
```

The $k$ unit rows form an identity matrix, so $\Lambda$ is a lattice of rank $d=n-k$. Indeed the images of the remaining coordinate vectors are a lattice basis. The dependence space of $U$ is $A\mathbb R^k$. Choose a linear form taking nonzero values of distinct absolute values on $S$, possible by avoiding finitely many proper hyperplanes. Its values supply a cosimple dependence. Also every nonzero vector in $A\mathbb R^k$ has support at least three, by evaluating on the first three positive multiples of a coordinate unit. So $U$ is reduced and has no zero vector.

For signed notation put $e_{-x}=-e_x$ for $x\in S$, and $e_0=0$. Write $`B^\circ=B\setminus\{0\}`$. We use the same symbol for a row $x$ and its point in the box.

## 1. Width three forces an assignment of signed units

Suppose a translate of $Z[W]$ lies in $Z[U]$, where $W=(w_1,\ldots,w_m)$ is any spanning cosimple list of nonzero vectors in $\Lambda$. It need not generate $\Lambda$ as a lattice. We will prove that there are signed coordinate units $\sigma(x)$ in $\mathbb Z^m$ for $x\in B^\circ$, with $\sigma(-x)=-\sigma(x)$, such that

```math
 w_j=\sum_{x\in S}\sigma(x)_j u_x\qquad(1\le j\le m).
 \tag{1}
```

An integral functional on $\Lambda$ is exactly a vector

```math
 h\in L=\{h\in\mathbb Z^S:A^{\mathsf T}h=0\}
```

of its values on $U$. Let $\Phi(h)\in\mathbb Z^m$ be its values on $W$. This is an additive map, and for $0\ne h\in L$,

```math
 3\le\|\Phi(h)\|_1\le\|h\|_1.
 \tag{2}
```

Indeed the two norms are the widths in this direction since widths add under Minkowski sum. The upper bound follows from containment. For the lower bound, $W$ spans, so $\Phi(h)$ is nonzero. Its dot product with the cosimple dependence vanishes. No nonzero integer vector of length one or two in this norm can do that.

For every unordered triple $T$ of nonzero points of $B$ summing to zero, repetitions allowed, put $h_T=\sum_{x\in T} e_x$, counting multiplicities. It lies in $L$ and has norm three because $T$ cannot contain opposite points. Thus $\Phi(h_T)$ has norm exactly three.

Represent an integer vector as a set of signed units with copy indices. For example, a coordinate $-2$ at $j$ contributes $(-j,1)$ and $(-j,2)$. For two vectors $v,v'$ the size of the intersection of their sets is

```math
 \frac{\|v\|_1+\|v'\|_1-\|v-v'\|_1}{2}.
```

Fix $x\in B^\circ$. Two different triples $T,T'$ containing $x$ share exactly one term counting multiplicity, since two terms determine the third. Hence $`\|h_T-h_{T'}\|_1=4`$. By (2) their images differ by a vector of norm between three and four. This norm is even, since the norm of an integer vector is congruent to the sum of its coordinates modulo two. So it equals four. The corresponding sets of three signed units with copy indices meet in exactly one element.

There are at least nine triples through $x$. Indeed there are $\prod_i(2a_i+1-|x_i|)$ ordered pairs of box points summing to $-x$, at least $4\cdot5=20$ under our hypotheses. Discarding the two pairs involving zero and forgetting order leaves at least nine triples, and at least eleven for half-sides 3 and 5.

A family of more than seven three-element sets meeting pairwise in exactly one element has a common element. Otherwise each element occurs in at most three sets, by intersecting the sets through it with a set missing it. Counting the other sets meeting a fixed one then gives at most $1+3(3-1)=7$ sets.

Thus there is a unique common element. Its copy index is one, since all smaller indices would also be common. Define $\sigma(x)$ to be the associated signed coordinate unit. Negating all terms proves $\sigma(-x)=-\sigma(x)$. Two consequences will be used repeatedly.

* If $x,y\in B^\circ$ are distinct and $x-y\in B$, then $\sigma(x)\ne\sigma(y)$. Indeed the image of the triple $x,-y,y-x$ contains $\sigma(x)$ and $-\sigma(y)$, and a vector in this representation never contains opposite signed units.
* If the three labels $\sigma(x),\sigma(y),\sigma(z)$ in a zero-sum triple are distinct then they account for its entire image, since its norm is three.

In particular whenever a triple has distinct terms and all their pairwise differences belong to $B$, its image is exactly the sum of its labels.

## 2. The assignment determines all widths

Extend $e_x\mapsto\sigma(x)$ from $x\in S$ linearly to a map $P:\mathbb Z^S\to\mathbb Z^m$. We claim $\Phi=P$ on $L$.

Write $b_i$ for the coordinate units in $\mathbb Z^k$. For $x\in B$ let

```math
 r_x=e_x-\sum_{i=1}^k x_i e_{b_i}\in L,\qquad
 F(x)=(\Phi-P)(r_x).
```

Then $F$ is odd and vanishes at zero and at every $b_i$. If $x=y+z$ with $y,z,-x$ a triple with distinct labels, then

```math
 F(x)=F(y)+F(z)
 \tag{3}
```

by applying the second consequence to $r_y+r_z-r_x=h_T$. We prove $F=0$ on the whole box using only such triples. The point of the argument is to handle the possibility of repeated labels without assuming (3) for those triples.

**Start with the unit cube.** On the box with all half-sides one, split a point with at least two nonzero coordinates into two nonzero summands with disjoint supports. The triple has distinct terms and pairwise differences in $B$. Induction on the support size gives $F=0$ here.

**Reach half-sides two.** Enlarge one coordinate at a time, first a coordinate $j$ with $a_j\ge4$. To add a point with new coordinate 2, split that coordinate as $1+1$. To make the summands different, split one other coordinate into two distinct entries in its old interval.

* At the first enlargement any other coordinate works. Use $1+(-1)$ for zero, and $0+t$ for $t=\pm1$.
* At later enlargements use coordinate $j$. Use the same splits and also $0+t$ for $t=\pm2$.

Split each remaining coordinate as evenly as possible into integers. Both summands are in the old box, nonzero and distinct. They differ from $-x$ in the new coordinate. Their mutual differences have absolute values at most two in each coordinate. For the differences with $-x$, the absolute values are at most three, except possibly at $j$ where four is allowed. Thus (3) applies. Negation treats the new coordinate $-2$.

**Enlarge any half-side by one.** Suppose $F$ vanishes on a box of half-sides $c_i\ge2$ inside $B$. Enlarge coordinate $i$ when $c_i\lt a_i$. For $x$ on the new positive face choose $j\ne i$. We give two splittings of $x$, using $(1,c_i)$ in coordinate $i$ for both. In coordinate $j$ put

```math
 p=\lfloor x_j/2\rfloor,\qquad q=\lceil x_j/2\rceil,
 \qquad\text{and use }(p,q)\text{ or }(p-1,q+1).
```

In all other coordinates take the same balanced split both times. All four summands lie in the old box since $c_j\ge2$. They are nonzero and distinct, using coordinates $i$ and $j$. In coordinate $i$ they vary by at most $c_i-1$, in coordinate $j$ by at most three and elsewhere by at most one. Thus any two differ by a point of $B$.

Their four labels are therefore distinct. At most one equals $\sigma(-x)$, so one splitting gives a triple with distinct labels. Equation (3) proves $F(x)=0$. Negation handles the other face. This finishes the enlargement.

Finally $h=\sum_{x\in S}h_x r_x$ for every $h\in L$, since $\sum h_x x=0$. Hence $\Phi=P$ on $L$. Evaluating on every integral functional gives (1).

## 3. Excluding a proper grouping

Every coordinate $j$ must occur among the signed units, since otherwise (1) gives $w_j=0$. In particular $m\le n$. If $m=n$, the assignment is a signed permutation and (1) gives the claimed equality of generating lists. Suppose $m\lt n$. Since $W$ spans dimension $n-k$ and has a nontrivial dependence,

```math
 1\le n-m\le k-1.
```

Let $\lambda$ be a cosimple dependence of $W$. By (1), $P^{\mathsf T}\lambda$ is a dependence of $U$, so $P^{\mathsf T}\lambda=A t$ for some real $t\in\mathbb R^k$. On $B^\circ$ the linear form $x\mapsto x\cdot t$ thus takes the values $\sigma(x)\cdot\lambda$. On $B$ it takes exactly $2m+1$ distinct values and vanishes only at zero.

As $|B|=2n+1$, two different points have the same value. Their difference $z\ne0$ is primitive. Otherwise dividing by the gcd of its coordinates gives a nonzero point of $B$ where the form vanishes, since $|z_i|\le2a_i$. Draw the directed edges $x\to x+z$ when both endpoints belong to $B$. They form disjoint paths, allowing isolated vertices, and the form is constant along each path. The number of edges is therefore at most $|B|-(2m+1)$. Counting the possible initial points gives the necessary condition

```math
 \prod_{i=1}^k(2a_i+1-|z_i|)\le 2(n-m)\le 2(k-1).
 \tag{4}
```

For $k=2$ with half-sides 3 and 5, the only possible pairs of absolute values in (4) are

```math
 (6,10),\qquad(5,10),\qquad(6,9).
```

None is primitive. This rules out $m\lt n$, and the dimension is $(7\cdot11-1)/2-2=36$. A strong lonely runner zonotope would have just 37 generators. This proves the counterexample.

## 4. Arbitrary excess over the dimension

Fix $k\ge2$. For every tuple of nonnegative integers $b=(b_1,\ldots,b_k)$ with $\prod_i(1+b_i)\le2(k-1)$ take a different odd prime $p_b$. There are only finitely many tuples. By the Chinese remainder theorem choose arbitrarily large positive half-sides satisfying

```math
 2a_i\equiv b_i\pmod{p_b}
 \qquad\text{for every }i\text{ and every such }b.
```

If (4) held, set $b_i=2a_i-|z_i|$. The prime $p_b$ would divide every $z_i$, contrary to primitivity. Thus every full-dimensional cosimple lattice zonotope contained up to translation has the original generators up to signs and order. The dimension $d=(|B|-1)/2-k$ can grow arbitrarily large, and the excess is exactly $k$.

[Sources, scope and checks](AUDIT.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1924)
