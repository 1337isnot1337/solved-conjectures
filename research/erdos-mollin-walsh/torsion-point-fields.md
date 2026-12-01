# Class group obstructions over smaller fields

**Partial theorem for Erdős #364.** Let $4\mid n$, $n>0$, $n^3-n=Dw^2$ with $D$ squarefree, and $E_D:Y^2=X^3-D^2X$. Suppose $p$ is an odd prime dividing $D$ and $p^j\mid w$ for $j\ge1$. There is a point $T$ of order $p^j$ for which the field $F=\mathbb Q(T)$ has an everywhere unramified cyclic extension of degree $p^j$ splitting completely above all odd primes dividing $D$. We can take

```math
[F:\mathbb Q]\le
\begin{cases}
2\varphi(p^j),&p\equiv1\pmod4,
\\ p^{2j-2}(p^2-1),&p\equiv3\pmod4.
\end{cases}
```

In particular when $3\mid D$ a powerful triple forces a specified number field of degree at most eight to have class number divisible by three even after the odd twist primes are inverted. At the full squarefree level, the torsion field in the [rank-two class group obstruction](torsion-class-groups.md) also has a description using just the two fixed curves $E_1$ and $E_2$.

## Descent to one torsion point

Set $m=p^j$, $K=\mathbb Q(E_D[m])$, and $L=K(U)$ for $mU=P=(Dn,D^2w)$. In coordinates on the division points $U+v$, the Galois group over $\mathbb Q$ consists of all affine transformations $(a,g):v\mapsto a+gv$, with $a\in E_D[m]$ and $g\in G=\mathrm{Gal}(K/\mathbb Q)$. Indeed it projects onto $G$ and contains every translation by the [full-degree theorem](torsion-class-groups.md). If a subgroup $H\le G$ fixes a surjective linear functional $\lambda:E_D[m]\to\mathbb Z/m\mathbb Z$, then $(a,h)\mapsto\lambda(a)$ defines a surjective homomorphism over the fixed field $K^H$. Its kernel cuts out a cyclic extension of degree $m$.

At an odd $q\mid D$, the original point $P$ is $m$-divisible over $\mathbb Q_q$. Every decomposition group above $q$ therefore fixes a point in the affine space of division points. For the subgroup over $K^H$, all affine transformations $(a,h)$ in such a decomposition group satisfy $a=(1-h)v$ for that fixed $v$. Their images under $\lambda$ vanish. This proves complete splitting over $K^H$, including at the residue characteristic $p$.

At residue characteristics different from $p$, inertia in $L/\mathbb Q$ has order prime to $p$. Indeed $L/K$ is unramified and inertia on the $p$-adic Tate module of $E_D$ is finite by potentially good reduction. This finite group injects on reduction modulo $p$, since the odd principal congruence subgroup is torsion-free. On $E_D[p]$ the Galois group is contained in the normalizer of the split or nonsplit Cartan for $\mathbb Z[i]$. Its order divides $2(p-1)^2$ or $2(p^2-1)$, both prime to $p$. Thus this inertia vanishes in the cyclic quotient; the odd degree also prevents ramification at infinity. This argument does not require the stabilizer $H$ itself to have order prime to $p$.

Here is the choice of $H$. Complex uniformization identifies $E_D[m]$ with the free rank-one module over $A=\mathbb Z[i]/m$, since the complex period lattice is a fractional ideal up to scalar and $\mathbb Z[i]$ is principal. Galois maps act as multiplication by a unit, possibly followed by conjugation, according to their action on the endomorphism $i$. This explains the Cartan normalizer used above. [Lozano-Robledo, Galois representations attached to elliptic curves with complex multiplication](https://arxiv.org/abs/1809.02584)

If $p$ splits in $\mathbb Z[i]$, identify $A$ with two copies of $\mathbb Z/m\mathbb Z$ in direct product. Take $T=(1,0)$. Its stabilizer $H$ acts diagonally with first coordinate multiplier one, so first-coordinate projection is invariant. Its orbit has size at most $2\varphi(m)$, since an orbit point generates one of the two coordinate lines. If $p$ is inert, take $T=1$ in $A$. Its stabilizer has size at most two, since a unit fixing $1$ is the identity, and conjugation fixes $1$. Average a linear functional taking $T$ to one over the stabilizer, dividing by its order modulo $m$. This gives an invariant surjection. The orbit consists of primitive vectors, of which there are $p^{2j}-p^{2j-2}$. In both cases $K^H=\mathbb Q(T)$.

## The octic field at three

When $p=3$, $j=1$, the inert-case argument works for **any** nonzero three-torsion point, since each nonzero vector is an $A$-basis and its stabilizer still has order at most two. Choose $u=\sqrt{1+2/\sqrt3}$. Then $3u^4-6u^2-1=0$, and the three-division polynomial on $E_D$ gives a torsion point with coordinates $X=Du$, $Y=Dv$, where $v^2=D(u^3-u)$. Set $`z=\sqrt3\,v`$. Then

```math
z^8-24D^2 z^4-48D^4=0,\qquad
\sqrt3=\frac{z^4-12D^2}{8D^2},\qquad
u=\frac{z^2}{2\sqrt3 D}.
```

These identities and $u^2-1=2/\sqrt3$ show $\mathbb Q(T)=\mathbb Q(z)$. Thus $3\mid D,w$ forces a cyclic unramified cubic extension of this field split above $D_{\rm odd}$. A class group computation excluding that quotient would rule out a powerful triple of this twist. Passing the test still leaves the original Diophantine conditions.

## The field at the full squarefree level

Write $D=\delta M$ with $`\delta\in\{1,2\}`$, $M>1$ odd and squarefree. Then

```math
\mathbb Q(E_D[M])=\mathbb Q(E_\delta[M]).
```

Indeed $E_D$ is the quadratic twist of $E_\delta$ by $M$. The right-hand field contains $\mu_M$ by the Weil pairing. It also contains $i$: the endomorphism $(X,Y)\mapsto(-X,iY)$ acts on its rational $M$-torsion, and any nonzero odd torsion point has $Y\ne0$. In the latter argument both the point and its image are rational over the full torsion field. Hence $\sqrt M$ is in the field, by the quadratic Gauss sum for the odd fundamental discriminant $(-1)^{(M-1)/2}M$ and the availability of $i$. The identical argument applies to the left-hand field. Over $\mathbb Q(\sqrt M)$ the two curves and their torsion sets are isomorphic, proving equality in both directions. The same quadratic twist multiplies the action on the torsion module by its character; the field equality does not identify those two actions.

Consequently, at a putative powerful triple the full-level obstruction involves the class group of $\mathbb Q(E_\delta[M])$ after removing primes above $M$. One still needs an obstruction there for the specific twisted representation, or an independent restriction on the point. The fixed-level examples in the [preceding result](torsion-class-groups.md) explain why a test involving only a predetermined subset of the ramified primes is insufficient.

## What the class group tests detect

For rank at least two, the existence of the indicated class group quotients alone is automatic. More precisely, on any such twist and for any odd $m>1$ supported on $D$, there is a rational point $R$ whose class modulo $p$ is nonzero globally for each $p\mid m$ and which is $m$-divisible over $\mathbb Q_q$ for every odd $q\mid D$. This point need not come from a center.

Choose a basis of the free group. At $p^j\Vert m$ the local coordinates of the basis give one row over $\mathbb Z_p$. Its kernel contains a vector with at least one unit coordinate, since the rank is at least two: if the row is nonzero, divide out its common power of $p$ and solve using one unit entry. Reduce that vector modulo $p^j$. Use the Chinese remainder theorem on each coordinate to choose one integral vector meeting all these prescriptions. Its rational point $R$ has the asserted global and local properties by the [local coordinate theorem](local-divisibility.md). The full translation, ramification and splitting proofs use just these properties of $R$, so they apply unchanged. Thus a class group test can exclude a rank-one twist. At higher rank an obstruction would have to distinguish the particular class furnished by the integral center.

The following PARI/GP 2.19.1 computation illustrates the distinction. At $D=15$ the localized class group is trivial, excluding a powerful triple of that twist. At $D=138$ it is cyclic of order six and the rank is two. Here $n=24$ supplies a center whose product $n^3-n$ has three-adic valuation one. At $D=609$ the localized group is cyclic of order three, and $n=28$ actually has $v_3(n^3-n)=3$. Another prime occurs simply in this triple. The assertions about the class groups use full unconditional certification; the three values are checks of the general criterion.

```gp
check(D)={
  my(f=polredbest(x^8-24*D^2*x^4-48*D^4), B=bnfinit(f,1));
  my(pr=select(p->p!=2,Vec(factor(D)[,1])));
  my(S=concat([idealprimedec(B,p) | p<-pr]), C=bnfsunit(B,S)[5]);
  if(!bnfcertify(B),error("class group certification failed"));
  print(D," ",B.cyc," ",C[2]," ",ellrank(ellinit([-D^2,0]))[1..2]);
};
for(i=1,3,check([15,138,609][i]));
```

| $D$ | Ordinary class group invariants | Localized class group invariants | Rank bounds |
| --- | --- | --- | --- |
| $15$ | $2$ | trivial | $[1,1]$ |
| $138$ | $6,2$ | $6$ | $[2,2]$ |
| $609$ | $6,2$ | $3$ | $[2,2]$ |
