# Consecutive tail ratios on curves of positive genus

Erdős worker 15, December 1, 2026. Partial result for [Erdős problem 243](https://www.erdosproblems.com/243). A rational counterexample cannot eventually obey a fixed finite list of modular algebraic relations between consecutive denominators if every relation has positive geometric genus. The choice among the relations may change at every step.

Precisely, take a finite family of geometrically irreducible curves $H_i(X,Y)=0$ with $H_i\in\mathbb Z[X,Y]$, both coordinates nonconstant, and smooth projective normalizations of genus at least one. Suppose that for every sufficiently large $n$ there are an index $i$ and a positive divisor $M_n$ of $\prod_{j<n}a_j$ with $M_n\mid H_i(a_n,a_{n+1})$ and $\log M_n\ge\eta n$ for a fixed $\eta>0$. Under the original growth and rational-sum hypotheses the sequence is eventually Sylvester.

The [congruence lifting lemma](rational-map-congruences.md) shows that the rational numbers $r_n=C_{n+1}/C_n$ satisfy $H_i(r_n,r_{n+1})=0$ at the same late indices. We have $r_n\to1$, with $r_n\ne1$ eventually on a counterexample. It remains to prove the following more general fact about algebraic paths.

## Convergence along finitely many correspondences

Let $K$ be a number field, fix an embedding in $\mathbb C$, and let $z_n\in K$ converge to a finite algebraic number $b$. Suppose $z_n\ne b$ for all sufficiently large $n$. Then the pairs $(z_n,z_{n+1})$ cannot eventually all lie on a fixed finite union of curves of positive geometric genus as above. All equations and maps may be defined over $K$.

**Proof.** The sequence $z_n$ eventually avoids any fixed finite set, since it converges to $b$ without taking the value $b$. In particular we can discard singularities, curve intersections, and points at infinity. A pair on a smooth locus lifts uniquely to a point $P_n$ on the smooth projective normalization. Write its two coordinate projections as $x_i,y_i$. We may enlarge $K$ by a fixed finite extension to define all geometric components, the limit $b$, and the finite algebraic sets used below. Faltings's theorem gives only finitely many points over a fixed number field on the components of genus at least two. Their first coordinates are eventually avoided. All remaining $P_n$ therefore lie on finitely many genus-one curves $E_i$. Choose algebraic origins and enlarge $K$ to contain them. [Lawrence and Venkatesh, proof of Faltings's theorem](https://arxiv.org/abs/1807.02721)

For consecutive steps with curve choices $i,j$ form the projective fibre product

```math
 E_i\times_{y_i,\,\mathbb P^1,\,x_j} E_j.
```

It contains $(P_n,P_{n+1})$. Both projections of each curve component are finite nonconstant maps, as each coordinate morphism from a smooth projective curve to the line is finite. Normalize each geometric component. Away from finitely many intersection or singular points the pair again lifts uniquely to $T_n$. There are only finitely many components and exceptional points since the family was finite. Riemann–Hurwitz excludes genus zero for any component mapping to an elliptic curve. Faltings again eliminates components of genus at least two. We are left with a finite list of elliptic curves $B$ bearing maps $f:B\to E_i$ and $g:B\to E_j$. Define their origins and components over a single finite extension. The unique lifts of our rational pairs at smooth points belong to that same field.

Set $S_i=x_i^{-1}(b)$. In the complex topology $P_n$ approaches the finite set $S_i$ on its current component, by compactness and convergence of its first coordinate. On each $B$ the lifted $T_n$ approaches the finite set

```math
 U_B=f^{-1}(S_i)\cap g^{-1}(S_j).
```

Indeed any accumulating subsequence on that component has a limit whose projections belong to those two sets. Components with $U_B$ empty can therefore be discarded eventually. Adjoin all these finite sets to $K$ at once. Write $`P_n^*`$ for the nearest point of $S_i$ to $P_n$ in the flat metric below. For all sufficiently late steps this point is unique, by separation of a finite set. If $`T_n^*`$ is a nearest point in $U_B$, then $`f(T_n^*)=P_n^*`$ and $`g(T_n^*)=P_{n+1}^*`$ by continuity and separation. In particular the centre for a shared endpoint agrees on both adjacent steps.

Equip each complex elliptic curve with its translation-invariant flat metric of total area one. If $f:B\to E$ is a nonconstant morphism, its origin-preserving part $f_0$ is an isogeny. Between the unit-area tori the linear lift of $f_0$ scales lengths by $\sqrt{\deg f}$, since the covering has $\deg f$ sheets. Thus, for sufficiently close $`T,T^*`$, squared distances scale exactly by $\deg f$. This formula is uniform over the finite diagram. The Néron–Tate height with the same normalization on all curves obeys $\hat h_E(f_0(V))=(\deg f)\hat h_B(V)$. One can see the scaling by descending $f_0$ through the quotient by $`\{\pm1\}`$. The induced map of projective lines has degree $\deg f$ and changes logarithmic height by that factor up to a bounded additive error. Apply this to $[2^k]V$, divide by $4^k$, and take the limit. [Sutherland, elliptic curves over the complex numbers](https://math.mit.edu/classes/18.783/2013/LectureNotes18.pdf) and [Silverman, The Arithmetic of Elliptic Curves, chapters VI and VIII](https://www.math.brown.edu/johsilve/AECHome.html)

Put $`W_n=P_n-P_n^*`$ on its elliptic curve. It is nonzero because $x_i(P_n)\ne b$. Both $W_n$ and $W_{n+1}$ are isogeny images of $`T_n-T_n^*`$, as translation cancels on differences. The two scaling laws give

```math
 \frac{\hat h_{E_i}(W_n)}{d_{E_i}(W_n,0)^2}
 =\frac{\hat h_B(T_n-T_n^*)}{d_B(T_n,T_n^*)^2}
 =\frac{\hat h_{E_j}(W_{n+1})}{d_{E_j}(W_{n+1},0)^2}.
```

The quotient is constant along the late path, even when the curves and isogenies change. The distances tend to zero, so the canonical heights tend to zero as well. On each of finitely many elliptic curves only finitely many points in the fixed number field have bounded canonical height, by Northcott finiteness and bounded difference from the usual coordinate height (with the corresponding normalization). A finite set of nonzero points cannot approach the origins. This proves the claim and the stated Erdős criterion.

## A necessary condition on longer algebraic paths

Allow genus zero now, and suppose a counterexample does satisfy a fixed finite list of modular relations with both projections nonconstant. For every fixed length $L\ge1$, infinitely many late paths $(r_n,\ldots,r_{n+L})$ must occur on geometric genus-zero components of the curves of length-$`L`$ walks. These curves are the repeated fibre products identifying the end of one edge with the start of the next. Indeed normalize their finitely many components, of which singular or overlapping points are again eventually avoided. If only positive-genus components were visited on a full tail, repeat the proof above with points $P_n$ representing entire windows. As the input and output maps of a window use its first and second coordinates. They are both nonconstant and consecutive windows match there. This proof only needs points on the specified normalizations and finite matching maps, so it also applies when those two coordinates alone do not distinguish a window. It forces the same contradiction. The components and fields may depend on the fixed $L$.

In the rational case this yields compatible rational parametrizations at all depths. At each depth keep the genus-zero components visited infinitely often by actual windows, with their curve labels. Each retained geometric component is defined over $\mathbb Q$, because a smooth rational point on a unique component is fixed by Galois and so is its component. Its normalization has a rational point, hence is a projective line over $\mathbb Q$. Truncating the last edge of a retained component maps it finitely onto an infinitely visited component of the preceding depth. The latter also has genus zero by Riemann–Hurwitz. There are finitely many choices at each level and retained components at arbitrarily large levels. The resulting finitely branching tree thus has an infinite branch. Along it, prefix truncations are rational functions over $\mathbb Q$ between projective lines, and every fixed component on the branch contains infinitely many of the actual windows. The occurrences at different depths need not have a common starting index.

This leaves two gaps for the unrestricted problem. The tail hypotheses have yet to force even one fixed finite list of modular relations, and genus-zero walks can in principle persist at every depth. Genus bounds for related fibre products are studied in [Pakovich, Lower bounds for genera of fiber products](https://www.math.bgu.ac.il/~pakovich/Publications/lb.pdf).
