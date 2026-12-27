# Three colors for every ergodic compact abelian automorphism action

OpenAI Codex and Cinna Davis · 27 December 2026. A restricted version of https://github.com/1337isnot1337/solved-conjectures/issues/3049 .

**Theorem.** Let $`G=\mathbb Q_{>0}`$ act by continuous group automorphisms $`T_q`$ of any compact metrizable abelian group $`K`$, ergodically for Haar probability $`m`$. For every measurable three-coloring there are a color class $`E`$ and positive integers $`x,y,z`$ with $`x^2+y^2=z^2`$ such that

```math
m(T_x^{-1}E\cap T_y^{-1}E\cap T_z^{-1}E)>0.
```

This removes profiniteness from https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pythagorean-triples/profinite-three.md . It imposes no separation condition on $`\widehat K`$. A general shift with an invariant coloring measure need not be an automorphism system with Haar measure, so the original coloring problem remains open.

## The obstruction for Haar triples

Let $`S\le K^3`$ be a closed subgroup projecting onto both the first and second coordinates jointly and the first and third jointly. Suppose its projection on the last two coordinates contains the full diagonal. Let $`(A,B,C)`$ have Haar law on $`S`$.

**Lemma.** If some measurable $`f:K\to\mathbb F_3`$ has zero probability of a monochromatic triple, there is a character $`u\in\widehat K`$ of infinite order with

```math
(u,u,u)\in S^\perp.
\tag{1}
```

The sign in (1) is essential. For the circle with $`A+B+C=0`$, coloring by thirds really does have zero monochromatic probability. Representatives of three points strictly inside the same third have sum strictly between consecutive integers.

### A boundary of the coloring

Write $`L=\{t:(0,t)\in\pi_{BC}(S)\}`$. By the diagonal hypothesis the last pair projection is $`\{(b,c):c-b\in L\}`$. Its Haar law gives two independent uniform points in a common random coset of $`L`$. Both pairs involving $`A`$ have product Haar law. As in the subgroup lemma of https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pythagorean-triples/profinite-three.md , the expected number of matching pairs is at least $`3\sum_i m(f=i)^2\ge1`$. Our assumption bounds it above by 1. Hence there is exactly one match almost surely, equivalently

```math
f(A)+f(B)+f(C)\ne0 \quad\text{almost surely}.
\tag{2}
```

Let $`P`$ be the closed subgroup of all $`t`$ with $`f(\cdot+t)=f`$ almost everywhere. Put $`J=K/P`$, write $`\pi:K\to J`$, and set $`H=\pi(L)`$. These are compact metrizable groups. Averaging the color indicators over $`P`$ gives a measurable representative on $`J`$ with no nonzero periods.

We first show $`H`$ is infinite. Otherwise take an open neighborhood $`U`$ of zero in $`K`$ small enough that $`(U-U)\cap L\subseteq P`$. On $`S\cap U^3`$ the last two colors then agree almost surely, using the representative just chosen. The projection of this relatively open neighborhood to $`(A,B)`$ contains $`V^2`$ for some open neighborhood $`V`$ of zero, since the projection is an open surjective homomorphism. For every such pair the conditional Haar measure on its fiber gives positive mass to $`C\in U`$, as this is a nonempty relatively open subset. The set of pairs of matching colors in $`V^2`$ has positive product measure. Integration gives a monochromatic triple with positive probability, a contradiction.

For each $`a\in K`$ let $`\sigma_a`$ be Haar measure on the coset of pairs $`(b,c)`$ with $`(a,b,c)\in S`$. Both marginals are $`m`$. Set

```math
h_i(a)=\sigma_a\{f(b)+f(c)=-i\}\qquad(i\in\mathbb F_3).
```

These functions are continuous. For continuous tests this follows by averaging over the kernel and descending to the quotient. Continuous approximations of the color indicators in $`L^1(m)`$ with values in $`[0,1]`$ give uniform approximations of each $`h_i`$ since both marginals are fixed. By (2), $`h_i`$ vanishes on the support of $`1_{\{f=i\}}m`$.

Call a point a boundary point if it belongs to two such supports. There is a boundary point $`a_*`$, since disjoint closed supports would give a locally constant representative, an open period subgroup and a finite $`J`$. If the two indices there are $`i,j`$, the two corresponding probabilities vanish. Thus for the remaining sum value $`d`$,

```math
f(b)+f(c)=d \quad \sigma_{a_*}\text{-almost surely}.
\tag{3}
```

### The two maps on the quotient

Whenever $`(s,0,t)\in S`$, translation of the last coordinate by $`t`$ carries $`\sigma_{a_*}`$ to $`\sigma_{a_*+s}`$. If $`s\in P`$, translation by $`s`$ preserves each restricted color measure and its support. Therefore (3) holds with exactly the same $`d`$ at $`a_*+s`$. Subtracting the identities and using the Haar marginal of $`c`$ gives $`t\in P`$. Since every $`s\in K`$ and every $`t\in L`$ occurs in some such triple, we have a continuous surjective homomorphism

```math
\alpha:J\to H,\qquad \pi(s)\mapsto\pi(t)
\quad\text{when }(s,0,t)\in S.
```

Indeed the implication just proved makes the image of the compact relation a graph, so the homomorphism is continuous. Likewise when $`(0,s,t)\in S`$, translation by $`(s,t)`$ preserves $`\sigma_{a_*}`$. Subtracting (3) gives

```math
f(b+s)-f(b)+f(c+t)-f(c)=0 \quad\sigma_{a_*}\text{-almost surely}.
\tag{4}
```

In particular $`s\in P`$ if and only if $`t\in P`$. Both $`s`$ and $`t`$ range over $`K`$, so we have a continuous automorphism $`\beta:J\to J`$ sending $`\pi(s)`$ to $`\pi(t)`$ for these triples.

For $`t\in K`$ write $`D_t(c)=f(c+t)-f(c)`$. Its distribution depends only on $`\pi(t)`$. The subgroup $`E_0\le J`$ of translations with almost surely constant increment has size at most 3, since the constant is a homomorphism to $`\mathbb F_3`$ with trivial kernel. For every $`a=a_*+s`$, pick $`(s,0,t)\in S`$. By (3) the probabilities $`h_i(a)`$ give the law of

```math
d+D_t(c),\qquad c\sim m,\qquad \pi(t)=\alpha(\pi(a-a_*)),
\tag{5}
```

at the values $`-i`$. At least one $`h_i(a)`$ vanishes for every $`a`$, since the three supports cover $`K`$. At most one vanishes unless $`\alpha(\pi(a-a_*))\in E_0`$. This exception is Haar-null because $`H`$ is infinite and $`\alpha\pi`$ surjective. The index of the unique zero is $`f(a)`$ almost everywhere. Thus any element in the kernel of $`\alpha\pi`$ is a period by (5). This proves that $`\alpha`$ is injective as well.

### The quotient is a circle up to finite components

By (5), for each shift in $`H`$, at least one of the three increment values has probability zero. For shifts near zero the probability of a zero increment is positive, by continuity of translations in $`L^1`$. Choose finitely many characters of $`H`$ whose common kernel $`N`$ is inside that neighborhood. Such a choice follows from separation by characters and compactness away from the neighborhood. On $`N`$ every shift has at most one nonzero increment value of positive probability.

The translation argument in the section “Changes in just one direction” of https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pythagorean-triples/profinite-three.md applies to $`N`$ acting by translations on $`J`$. That argument uses only compactness and the increment condition. It gives an open subgroup of periods in $`N`$. Since the coloring on $`J`$ has trivial period group, $`N`$ is finite. The annihilator of $`N`$ in $`\widehat H`$ is generated by the finitely many chosen characters, and the quotient embeds into $`\widehat N`$. Hence $`\widehat H`$ is finitely generated.

Since $`J\simeq H`$, restriction $`\widehat J\to\widehat H`$ is a surjection between isomorphic finitely generated abelian groups, and is injective. Consequently $`H=J`$ by duality, and $`\alpha`$ is an automorphism of $`J`$. The image of $`S`$ in $`J^3`$ is precisely the graph

```math
z=\alpha x+\beta y .
\tag{6}
```

Indeed decompose any element as a sum of elements of the forms $`(s,0,t)`$ and $`(0,s',t')`$. Its first two projected coordinates are unrestricted.

Write $`F`$ for the coloring on $`J`$. The supports of its restricted color measures pull back under $`\pi`$ to the corresponding supports on $`K`$. This follows by disintegrating Haar over the open quotient map, since every nonempty relatively open subset of a fiber has positive conditional measure. Hence (5) and injectivity of $`\alpha`$ give at most three boundary points in $`J`$. Off them $`F`$ is locally constant up to null sets. The group $`J`$ is a torus of positive dimension times a finite abelian group by the structure theorem for finitely generated abelian groups and duality. In dimension at least two, removing finitely many points from each torus leaves it connected. The coloring would be almost everywhere constant on every component, contrary to trivial periods. Therefore the identity component $`J^\circ`$ is a circle.

### Determining the signs

Identify $`J^\circ`$ with $`\mathbb R/\mathbb Z`$ and orient every circle component by this identification. The automorphisms $`\alpha,\beta`$ restrict to signs $`\epsilon_\alpha,\epsilon_\beta\in\{1,-1\}`$ on this circle. Near each boundary the arcs on its two sides have different colors. If they agreed, a neighborhood would meet only one color in positive measure. For every sufficiently small positive shift $`h`$ in the circle, each forward jump occurs as an increment on a set of positive measure. There are finitely many boundary points. By (5) and positivity of the zero increment, every forward jump is the same nonzero $`e\in\mathbb F_3`$. Hence the increment law for a sufficiently small positive shift has support $`\{0,e\}`$ and for a negative shift $`\{0,-e\}`$.

By (4) the law of the increment for $`\beta h`$ is the reflection of that for $`h`$, so $`\epsilon_\beta=-1`$. Let $`F_+,F_-`$ be the right and left colors at $`\pi(a_*)`$. By (5) the excluded values for the right color are $`-d,-d-\epsilon_\alpha e`$, and for the left color $`-d,-d+\epsilon_\alpha e`$. Thus

```math
e=F_+-F_-=2\epsilon_\alpha e=-\epsilon_\alpha e.
```

This gives $`\epsilon_\alpha=-1`$ as well. Choose an infinite-order character of $`J`$ nontrivial on its circle, and multiply it by the order of the finite component group. The resulting character $`v`$ still has infinite order and satisfies $`v\circ\alpha=v\circ\beta=-v`$ because the discrepancies before multiplication vanish on the identity component. Equation (6) now gives (1) with $`u=v\circ\pi`$. This completes the lemma.

## Selecting shapes that exclude the obstruction

Use the notation of the final section of https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pythagorean-triples/profinite-three.md . For each infinite-order $`u\in M=\widehat K`$, consider the cyclic module generated by $`u`$ under $`\mathbb Z[G]`$. After tensoring with $`\mathbb Q`$ it is nonzero. It is isomorphic as a module to the quotient of $`\mathbb Q[G]`$ by the annihilator of $`u\otimes1`$, sending the class of 1 to this generator. Quotient that ring by any maximal ideal. The resulting countable field of characteristic zero embeds in $`\mathbb C`$ by choosing a transcendence basis and extending across the algebraic extension. The group elements map to nonzero scalars $`c_u(q)`$, multiplicative in $`q`$. Thus

```math
U_a u+U_b u+u=0 \quad\Longrightarrow\quad c_u(a)+c_u(b)+1=0.
\tag{7}
```

Put $`\rho_u(q)=c_u(q)/|c_u(q)|`$. In the selection of shapes there we may impose, for every fixed infinite-order $`u`$, the additional eventual requirements

```math
\Re\rho_u(a)>0,\qquad \Re\rho_u(b)>0 .
\tag{8}
```

Here are details for simultaneous selection. The finite list of required stabilizations of $`b`$ gives an event $`b\in D`$ for which $`\eta_D(H_0)>0`$, with $`\eta_D`$ Haar on $`D^\perp`$ as in that proof. For any characters $`\gamma,\delta`$, integrating the two-character estimate gives

```math
\mathcal A[1_{\{b\in D\}}\gamma(a)\delta(b)]
\longrightarrow 1_{\{\gamma=1\}}
\eta_D\{\theta:\delta\theta\in H_0\}\ge0 .
```

Take a nonnegative continuous bump on the circle supported where the real part is positive, with absolutely summable nonnegative Fourier coefficients and positive constant term. One can convolve the indicator of a sufficiently short arc about 1 with its reflection. For a finite list of (8) multiply these bumps at the indicated phases and integrate on the event $`b\in D`$. The constant terms alone give a positive lower bound in the limit. Every other Fourier term has nonnegative limit, and the tails are uniformly small by absolute summability. Thus all required inequalities and stabilizations occur together with probability bounded away from zero. As before, the finitely many forbidden collisions cost a probability tending to zero.

Take the diagonal sequence of actual shapes and the subsequence with eventually constant Fourier coefficients from that proof. The limit subgroup $`S`$ has the two full projections and the last pair projection containing the diagonal. By (7) and (8), (1) fails for every infinite-order character. The lemma gives positive monochromatic probability for the limit, and continuous approximation under fixed Haar marginals transfers it to some actual shape. Rescale by $`T_z`$ to obtain the theorem.
