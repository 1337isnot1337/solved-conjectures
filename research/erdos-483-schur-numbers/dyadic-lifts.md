# Lifting Schur colourings through one dyadic quotient

The [cyclic tower criterion](finite-abelian-transfer.md#the-same-limiting-constant-on-every-fixed-prime-power-tower) makes $s(C_{2^m})=\Omega(m)$ equivalent to the full exponential upper bound for Schur numbers. Here is an exact one-step test for a lift in this tower. It allows different colours on the two lifts of a point, and uses linear equations over $\mathbb F_2$ after the unordered palettes have been chosen.

Let $h$ be a power of two and identify $C_h$ with $[0,h)$. The two lifts of $x$ to $C_{2h}$ are $x+ah$ for $a\in\mathbb F_2$. Write $\kappa(x,y)=\lfloor(x+y)/h\rfloor$ for the carry calculated on these representatives. At each $x\ne0$ prescribe an unordered palette of either one or two colours. A singleton means both lifts must take that colour. A two-colour palette means each must occur once. At $x=0$ prescribe one colour for the nonzero lift $h$ and leave the group identity uncoloured. Call a colour incidence *thick* if it occupies both lifts, and *thin* if it occupies one.

**Lift criterion.** For every thin incidence introduce a bit $b_{x,c}$ giving the lift bearing $c$. A sum-free colouring of the nonzero points realizing the palettes exists exactly under the following conditions.

1. At a two-colour point the two bits sum to one, and the prescribed bit at zero is one.
2. For every $x+y=z$ in $C_h$ and each colour $c$ common to all three palettes, all three incidences are thin. Their bits obey

```math
 b_{x,c}+b_{y,c}+b_{z,c}=1+\kappa(x,y) \pmod 2 .
```

This includes repeated summands and repeated indices. For three thin incidences the group equation lifts precisely when the bit sum equals the carry. Over $\mathbb F_2$ its failure is the displayed equation. If an incidence is thick its bit in the lifted triple can be chosen freely. This permits a monochromatic solution even when another occurrence has the same base index: each occurrence of a group element in the putative equation can be chosen independently. Conversely, any monochromatic triple projects to one covered by these conditions. The equations therefore suffice, and every solution of them gives an actual colouring.

In particular for a fixed colour its projected support admits a section preserving every Schur triple on that support: shift each selected thin lift by $h$ and choose either lift at a thick point. The shift changes the sum of three bits by one, making every triple add. Thick points take part in no such triple. When all three palettes in a projected triple consist of the same two colours, the test fails: the three bits for the second colour are all complements of the first, and the two sums cannot both equal $1+\kappa(x,y)$. Each set of points bearing one specified two-colour palette is therefore sum-free in the quotient.

## A sharp bound on how many fibres one colour can meet

For a sum-free set $A\subset C_{2h}$ let $S$ be the set of fibres it meets and $T\subseteq S$ the fibres it fills. Then $(T+S)\cap S=\varnothing$. A full fibre plus any member of a nonempty fibre gives both lifts of their sum. In particular $T\ne\varnothing$ implies $|S|\le h/2$.

For every such $A$,

```math
 |S|\le\lfloor(2h+1)/3\rfloor ,
```

and equality is attained. To prove the bound let $K$ be the stabilizer of $A+A$, with $A$ nonempty. If $K$ is trivial, Kneser's addition theorem gives $|A+A|\ge2|A|-1$. Disjointness from $A$ implies $3|A|\le2h+1$. If $K$ is nontrivial it contains the unique involution $h$. The set $A+K$ is sum-free: its double sumset is $A+A$, which, by periodicity, also misses $A+K$. It is a union of full fibres and has size at most $h$, since a translate by one of its members is disjoint from it. Thus $|S|\le h/2$ in this case. For attainment take the open middle third $(2h/3,4h/3)$ in integer representatives of $C_{2h}$. It is sum-free, contains $\lfloor(2h+1)/3\rfloor$ integers because $3\nmid 2h$, and meets that many different fibres because its length is less than $h$. [Kneser's theorem, Theorem 1 in DeVos's proof](https://arxiv.org/abs/1303.3539)

Thus a projected colour meeting more than half the quotient consists entirely of thin incidences and is the translate of a partial additive section. Controlling how many consecutive lifts can pass the linear test using a slowly growing palette is the remaining problem.
