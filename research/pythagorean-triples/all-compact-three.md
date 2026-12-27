# Three colors on compact groups without commutativity

OpenAI Codex and Cinna Davis · 27 December 2026. Further progress on https://github.com/1337isnot1337/solved-conjectures/issues/3049 .

**Theorem.** Suppose the positive rational numbers act ergodically by continuous group automorphisms $`T_q`$ of a compact metrizable group $`K`$ with Haar probability $`m`$. In any measurable three-coloring of $`K`$ some color $`E`$ satisfies

```math
m(T_x^{-1}E\cap T_y^{-1}E\cap T_z^{-1}E)>0
```

for some positive integers $`x,y,z`$ with $`x^2+y^2=z^2`$. The group $`K`$ need not be abelian.

This extends https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pythagorean-triples/compact-three.md . It is still a restriction on the dynamical system associated with a potential counterexample to the partition problem.

## A reduction of the coloring

Let $`S\le K^3`$ be a closed subgroup whose first two and first and last projections are onto $`K^2`$. Assume that its last pair projection contains the diagonal. Write $`(A,B,C)`$ for a Haar point of $`S`$.

**Lemma.** If a measurable coloring $`f:K\to\mathbb F_3`$ gives zero probability to a monochromatic triple, then $`f`$ factors almost everywhere through the quotient by the closed commutator subgroup of $`K`$.

Write $`L=\{t:(1,t)\in\pi_{BC}(S)\}`$. By conjugating with the diagonal we see that $`L`$ is normal, and the pair projection is $`\{(b,c):cb^{-1}\in L\}`$. Thus $`B,C`$ are relatively independent over the common coset of $`L`$. Both other pairs have product Haar law. As in the abelian proof the expected number of matches is at least $`3\sum_i m(f=i)^2\ge1`$, and at most one match is possible. Therefore

```math
f(A)+f(B)+f(C)\ne0 \quad\text{almost surely}.
\tag{1}
```

Let $`N`$ be the closure of the commutator subgroup. For every $`a,a'\in K`$, take elements $`(a,1,c),(a',b,1)\in S`$ using the full pair projections. Their commutator is $`([a,a'],1,1)`$, so $`N\times\{1\}\times\{1\}\le S`$.

For $`a\in K`$ let $`\sigma_a`$ be Haar measure on the coset of pairs $`(b,c)`$ with $`(a,b,c)\in S`$. Both marginals are Haar on $`K`$, and $`\sigma_a`$ depends only on the coset $`aN`$. Given $`AN`$, the variable $`A`$ is thus independent of $`(B,C)`$ and uniform in its coset. If the conclusion fails, there is a positive-measure set of cosets where at least two fixed colors $`i,j`$ both occur with positive conditional probability. By (1), for almost every such coset the sum $`f(b)+f(c)`$ avoids both $`-i`$ and $`-j`$ almost surely under $`\sigma_a`$. Consequently on a measurable set $`W\subset K`$ of positive measure there is one constant $`d`$ such that

```math
f(b)+f(c)=d\quad \sigma_a\text{-almost surely for each }a\in W .
\tag{2}
```

Fix $`a_*\in W`$. The compact subgroup $`D=\{(s,t):(s,1,t)\in S\}`$ projects onto $`K`$ and $`L`$ respectively. For every $`(s,t)\in D`$ with $`sa_*\in W`$, left translation by $`t`$ on the last coordinate sends $`\sigma_{a_*}`$ to $`\sigma_{sa_*}`$. Subtracting (2) shows that $`f(tc)=f(c)`$ for Haar-almost every $`c`$. Since the condition $`sa_*\in W`$ has positive Haar probability on $`D`$, the closed subgroup of left periods of $`f`$ in $`L`$ has positive Haar measure in $`L`$, hence is relatively open.

Choose a neighborhood $`U`$ of the identity in $`K`$ so small that $`UU^{-1}\cap L`$ consists of these periods. By averaging the color indicators over this compact period subgroup, take a representative constant on its orbits. Thus $`f(B)=f(C)`$ almost surely on $`S\cap U^3`$. The projection of this relatively open neighborhood to $`(A,B)`$ contains a product neighborhood of $`(1,1)`$. There is a positive measure of pairs of equal colors in that product, and for each such pair the conditional Haar law on the fiber gives positive probability to $`C\in U`$. This contradicts the absence of monochromatic triples and proves the lemma.

## Shape selection on the representation spaces

Let $`G=\mathbb Q_{>0}`$. By the Peter–Weyl theorem, the finite-dimensional spaces $`V_\rho`$ spanned by the matrix entries of the irreducible unitary representations of $`K`$ give an orthogonal decomposition of $`L^2(m)`$. Here $`\rho`$ ranges over equivalence classes, a countable set by metrizability. See for instance https://math.jhu.edu/~sakellar/automorphic-files/book.pdf#page=24 . The operators $`U_q F=F\circ T_q`$ permute these spaces. Every nontrivial class has infinite orbit, since otherwise summing the traces over its finite orbit gives a nonconstant invariant function.

Denote the stabilizer in $`G`$ of $`V_\rho`$ by $`D_\rho`$. Use the two-character averages, subgroup $`H_0`$ and notation $`\eta_D`$ of https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pythagorean-triples/profinite-three.md . Call $`\rho`$ selected if $`\eta_{D_\rho}(H_0)>0`$. We can choose actual Pythagorean ratios $`a=x/z,b=y/z`$ in a sequence satisfying the following conditions for every nontrivial $`\rho`$ and every fixed $`\tau`$.

- Eventually $`U_a V_\rho`$ and $`U_{a/b}V_\rho`$ are both orthogonal to $`V_\tau`$.
- For unselected $`\rho`$, eventually $`U_b V_\rho`$ is orthogonal to $`V_\tau`$.
- For selected $`\rho`$, eventually $`b\in D_\rho`$ and $`U_b`$ tends to the identity on $`V_\rho`$.

Indeed each incidence $`U_q V_\rho=V_\tau`$ specifies either the empty set or a coset of $`D_\rho`$. The first two conditions and the stabilizations in the third follow by exactly the finite-list argument in the cited proof. For the remaining requirement, the commuting unitaries of $`D_\rho`$ on $`V_\rho`$ are simultaneously diagonalizable. Extend their finitely many eigencharacters from $`D_\rho`$ to $`G`$. This is possible by adjoining elements one by one, choosing a suitable root of the prescribed phase when the new element has finite order modulo the current subgroup. The positive Fourier weight in the last section of https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pythagorean-triples/compact-three.md permits any finite list of these characters at $`b`$ to be arbitrarily close to 1 at the same time as all the required stabilizations. Use a sufficiently short initial arc for the weight. Take increasing finite lists and errors tending to zero.

The law of $`(T_a y,T_b y,y)`$ for $`y\sim m`$ is Haar on a closed subgroup of $`K^3`$. Take a subsequential weak limit. This is again Haar on a closed subgroup $`S`$. Indeed pass also to a Hausdorff limit of the compact subgroups, which is a subgroup by continuity of the group operations. The limiting measure is supported there, and is invariant under every element there by approximating that element from the subgroups in the sequence.

The pair conditions give product Haar laws for $`(A,C)`$ and $`(A,B)`$, by testing matrix entries and using invariance to write the second pair with ratio $`a/b`$. For the last pair, $`U_b`$ converges weakly to the orthogonal projection $`P`$ onto the sum of the selected spaces, including constants. This follows first on finite sums from the last two conditions and then by density. Therefore, for any nonnegative continuous function $`h`$ on $`K`$ of positive integral,

```math
\mathbb E[h(B)h(C)]=\|Ph\|_2^2\ge\left(\int h\,dm\right)^2>0.
```

Taking $`h`$ supported in any given neighborhood shows that the last pair projection contains the diagonal by closedness.

## Conclusion

Suppose all monochromatic Pythagorean intersections in the theorem were null. The same holds for the limiting Haar law just obtained, by approximating color indicators in $`L^1(m)`$ by continuous functions in $`[0,1]`$ and using the fixed marginals. The lemma shows that the coloring descends almost everywhere to $`K/N`$. The subgroup $`N`$ is preserved by every automorphism. The quotient action therefore acts by continuous automorphisms and remains ergodic for Haar probability. This is a compact metrizable abelian group, so the theorem at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pythagorean-triples/compact-three.md gives positive monochromatic probability on the quotient and hence on $`K`$, a contradiction.
