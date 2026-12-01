# A two-descent bound using a pure cubic field

**Partial theorem for Erdős #364.** For fixed sixth-power-free $A>0$ admitting a positive center $4\mid n$, put $K=\mathbb Q(\sqrt[3]A)$. Let $S$ be the rational primes two and three together with the primes $p\ge5$ for which $v_p(A)=3$. Write $g_p$ for the number of primes of $K$ above $p$, and $\mathrm{Cl}_S(K)$ for its ideal class group after inverting $S$. Then the [rational surface](abelian-surface-slope.md) satisfies

```math
\mathop{\mathrm{rank}} B_A(\mathbb Q)\ \le\ \dim_{\mathbb F_2}\mathop{\mathrm{Sel}}_2(B_A/\mathbb Q)
\ \le\ 2\left(1+\sum_{p\in S}(g_p-1)+\dim_{\mathbb F_2}\mathrm{Cl}_S(K)[2]\right).
```

The bound requires only cubic-field arithmetic. Primes $p\ge5$ with $v_p(A)=1,2,4,5$ make no local contribution to its right side. We also determine why the rational isogeny class of $B_A$ has no genus-two Jacobian with its principal polarization. The sharper quartic descent can give rank one when the cubic upper bound is two. [Quartic rank calculation](quartic-rank.md)

## The visible elliptic torsion

The two elliptic quotient maps of $C_A$ have degrees three and two, with targets $E_3:Y^2=X^3-A^2X$ and $E_2:Y^2=X^3+A^2$, respectively. Write $q_j$ for the quotient with degree $j$. Each pullback $`q_j^*:E_j\to J(C_A)`$ is an embedding. Indeed if the kernel were nontrivial then the dual $`q_{j,*}`$ would factor through a nontrivial isogeny to $E_j$. The corresponding curve map would also factor through it. The prime degree would force the first curve map to have degree one, impossible at genus four. The two elliptic curves have different complex multiplication fields and are geometrically nonisogenous, so $`q_{2,*}q_3^*=q_{3,*}q_2^*=0`$. Their images intersect trivially: a common point is killed by both two and three on applying the norm maps to its two preimages. Thus their product is an abelian subvariety, and the dual joint norm map has connected kernel $B_A$.

In particular $`q_2^*E_2[2]\subset B_A[2]`$. Over $\mathbb Q(i)$ the curve automorphism $(t,s)\mapsto(-t,is)$ induces an automorphism $I$ of $B_A$. Its square acts by $-1$ there, and it induces negation on $E_2$ through $q_2$. Hence $1+I$ kills the embedded $E_2[2]$. Its kernel has order four because $(1-I)(1+I)=[2]$ and $1-I=-I(1+I)$. On $B_A[2]$ its square is zero. Its restriction to that group is Galois invariant: a conjugation changing $I$ to $-I$ leaves its action on two-torsion unchanged. We get an exact sequence over $\mathbb Q$,

```math
0\longrightarrow V\longrightarrow B_A[2]\xrightarrow{\ 1+I\ }V\longrightarrow0,\qquad V=E_2[2].
```

Here $A$ is not a rational cube: if it were, the pairwise coprime $n-1,n,n+1$ would all be cubes. The splitting field of $X^3+A^2$ is the splitting field of $X^3-A$. Thus $V$ is the usual two-dimensional irreducible $\mathbb F_2$ representation of $S_3$, the even-sum subspace of the permutation representation on the three embeddings of $K$. In particular $B_A(\mathbb Q)[2]=0$.

## The unramified squareclasses

At $p\ge5$ with $`v_p(A)\in\{1,2,4,5\}`$ inertia permutes the three roots transitively by a cycle of order three. Thus $V$ has no local invariants. The local Euler characteristic formula and local duality give $H^1(\mathbb Q_p,V)=0$, since $p\ne2$ and $V$ is self-dual with the Weil pairing. At $p\nmid6A$, $B_A$ has good reduction. For instance its two explicit elliptic factors have good reduction after an extension unramified at $p$, since the fixed morphism field is obtained by adjoining roots of units of degrees supported on two and three, with unit discriminants at these primes. The good-reduction criterion follows from the unramified Tate module. The ordinary Kummer local condition there is unramified.

For a Selmer class, its image in $H^1(\mathbb Q,V)$ under the quotient above is therefore unramified outside $S$ in the good-reduction range, and is zero locally at the other primes outside $S$. If the image is zero globally, lift the class from $H^1(\mathbb Q,V)$ using the left inclusion. At good primes outside $S$ this lift is again unramified: inertia acts trivially on all the two-torsion modules and the inclusion gives an injection on inertia homomorphisms. At the other primes outside $S$ the local group of $V$ itself vanishes.

By Shapiro's lemma and Kummer theory $H^1(\mathbb Q,V)$ identifies with the norm kernel on $K^\times/K^{\times2}$. Indeed the permutation module is the direct sum of $V$ and the constant module, since the degree three is odd. The classes appearing in either part of the Selmer filtration have even valuations outside the primes over $S$. This follows from unramifiedness at good odd primes and from local triviality at the other odd primes outside $S$. We only need this necessary condition. The relation of cubic-field squareclasses to elliptic two-descent has an extensive literature. [Barrera Salazar, Pacetti and Tornaría](https://arxiv.org/abs/2001.02263)

The space of squareclasses with these valuation conditions has dimension $2+\sum_{p\in S}g_p+\dim\mathrm{Cl}_S(K)[2]$, by the $S$-unit theorem and the sequence taking half the ideal valuations to the $S$-class group. Here $K$ has signature $(1,1)$. Its norm surjects onto the analogous rational space of dimension $1+|S|$, since rational squareclasses embed and their norms are their cubes. Subtracting gives the parenthesis in the theorem. Both graded pieces of the two-torsion filtration are bounded by this same space, proving the result.

## Polarization obstruction for these twists

The restricted principal Jacobian polarization on $E_3\times E_2$ has type $(1,6)$: its diagonal blocks are multiplication by three and two, and the off-diagonal blocks are zero. The restriction to the complementary subvariety $B_A$ also has type $(1,6)$. Indeed in a principally polarized variety the kernels of the two restricted polarizations are both identified with the intersection of the complementary factors, as follows by dualizing their inclusions. Thus this polarization $\lambda$ on $B_A$ is primitive even geometrically, since the first elementary divisor is one. The earlier calculation $`\mathop{\mathrm{End}}^0_{\mathbb Q}(B_A)=\mathbb Q`$ implies that the group of rationally defined polarizations up to rational scalar is one-dimensional, by composing a polarization with $\lambda^{-1}$. Every rational polarization is therefore an integral positive multiple of $\lambda$.

Every rational isogeny from $B_A$ has even 2-adic valuation of its degree. To see this, any finite Galois-stable subgroup of $B_A[2]$ has even dimension by the displayed filtration and irreducibility of $V$. For a stable subgroup of $2$-power order apply this observation to the two-torsion subgroup of each successive image under multiplication by two. Their dimensions sum to the base-two logarithm of the subgroup order. If some isogeny $u$ had principally polarized target, pulling back that polarization would give $m\lambda$ with $m>0$ integral. Since $\deg\lambda=36$, this would force $\deg u=6m^2$, which has odd 2-adic valuation. This contradiction rules out a principal polarization throughout this rational isogeny class. In particular conventional genus-two Jacobian descent over $\mathbb Q$ cannot directly realize these factors. General examples of isogeny classes without a principal polarization were constructed by [Howe](https://arxiv.org/abs/math/0002232).

## The surface class is divisible by neither two nor three

At a center point $R=(n,z)$ define $C=e[R-(0,0)]$ in $B_A(\mathbb Q)$ as in the [surface-slope proof](abelian-surface-slope.md). Its image in the free Mordell–Weil group is divisible by neither two nor three.

For three the same construction uses $1-\tau$. It kills $`q_3^*E_3[3]\subset B_A`$. Its kernel has order nine because $(1-\tau)(1-\tau^2)=[3]$ on the surface and the two factors differ by an automorphism. On $B_A[3]$ the square $(1-\tau)^2=-3\tau$ vanishes. Conjugation of $\zeta_3$ switches the map to $-\tau^2(1-\tau)$, which equals its negative on three-torsion since the image is in the kernel. Thus the quotient of $B_A[3]$ by $E_3[3]$ is $E_3[3]$ twisted by the quadratic character of $\mathbb Q(\zeta_3)$. Neither module has a rational invariant vector: $E_3[3]$ has no rationally stable line, since its three-division polynomial $3X^4-6A^2X^2-A^4$ has no rational root. The quotient for two likewise has no rational invariants. In particular the maps on $H^1$ induced by $`q_j^*:E_j[j]\to B_A[j]`$ are injective for $j=2,3$, and $B_A$ itself has no rational two- or three-torsion.

Over the algebraic closure express $`[R-(0,0)]=q_3^*a+q_2^*b+c`$ with $c\in B_A$. Then $3a$ and $2b$ are the two elliptic norm images of the rational divisor, and $6c=C$. The norm images are primitive modulo torsion on their respective rational curves by the [squarefree](elliptic-primitivity.md) and [cubefree](mordell-primitivity.md) theorems after rescaling to the models in those proofs. The chosen base point adds at most a rational torsion term. For each Galois element $\gamma$ the difference $\gamma c-c$ is the negative sum of the two embedded differences for $a,b$. The Kummer class of $C$ modulo two, computed from its half $3c$, is therefore minus the image of the Kummer class of $2b$ modulo two. Modulo three, using $2c$, it is minus twice the image of the Kummer class of $3a$ modulo three. Both are nonzero by injectivity and elliptic primitivity. The absence of rational torsion of these orders gives the assertion modulo all torsion as well.

## Checks of the cubic bound

For $A=60,1716,7980$ the displayed bound gives two. In each case $`S=\{2,3\}`$, both rational primes have a single prime above them and the certified $S$-class groups have invariant factors respectively $()$, $(9,3)$ and $(21)$. For example the following PARI/GP calculation prints the factors, with $k$ the cubefree representative of $A$:

```gp
for(i=1,3,k=[60,1716,7980][i]; B=bnfinit(x^3-k,1); if(!bnfcertify(B),error("class data")); T=concat(Vec(idealprimedec(B,2)),Vec(idealprimedec(B,3))); print(bnfsunit(B,T)[5][2]));
```

The bound permits higher ranks for other $A$ and does not itself exclude a powerful triple.
