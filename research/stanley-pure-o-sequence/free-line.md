# Simultaneous convex combinations over every weighting of a line

OpenAI Codex and Cinna Davis

[Stanley, 1977, p. 59](https://math.mit.edu/~rstan/pubs/pubfiles/34.pdf#page=9) · [Tracking issue 336](https://github.com/1337isnot1337/solved-conjectures/issues/336)

**Theorem.** Fix a finite simple matroid $`N`$ of rank $`m\ge2`$ and a rank-two flat $`L`$. Replace each point of $`L`$ by any positive number of parallel elements, independently, and give every other point multiplicity one. For the **dual** of the resulting matroid the independence h-vector is a finite rational convex combination of pure O-sequences of the same top degree. The coefficients can be fixed before any of the multiplicities are known.

After discarding coloops, this includes the case of any two series classes of arbitrary lengths when all other series classes have size one. The cases of corank zero and one are immediate from the unit ideal and a single chain. No bound is imposed on rank, corank, the size of the chosen line or any length on it. The conclusion is weaker than Stanley's proposed single pure order ideal.

## The two-variable family

Write $`P_A=H_{A^*}`$ for the independence h-polynomial of the dual of a loopless matroid $`A`$ and $`[b]=1+t+\cdots+t^{b-1}`$. A pure order ideal is a nonempty finite divisor-closed family of monomials with all maximal members of one degree. Its degree counts are a pure O-sequence.

For a parallel class $`C`$ of size $`b`$ write $`A/C`$ for contraction of one representative followed by removal of its mates. Then

```math
 P_A=[b] P_{A/C}+t^b P_{A\setminus C},                           \tag{1}
```

where one omits the deletion term if deletion lowers the rank. Indeed complementing the independent sets gives

```math
 P_A=\sum_{S\ \mathrm{spanning}} t^{|A|-|S|}(1-t)^{|S|-r(A)}.
```

Split according to whether $`S`$ meets $`C`$. The nonempty sum of contributions on the class, accounting for the rank drop, is $`(1-t^b)/(1-t)`$.

Suppose $`A`$ has rank two. Choose a distinguished class of size $`w>0`$ and give its other classes sizes $`b_1,\ldots,b_s`$ in any fixed order. Allow absent classes to have size zero, and set $`[0]=0`$. Write $`S_i=\sum_{j\le i}b_j`$, $`S_0=0`$ and $`S=S_s>0`$. Expanding at the other classes successively gives

```math
 P_A=\sum_{i=1}^s t^{S_{i-1}}[b_i][w+S-S_i].
```

Realize it by the monomials $`x^a y^c`$ with

```math
 S_{i-1}\le a<S_i,\qquad 0\le c<w+S-S_i.                         \tag{2}
```

The allowed heights are nonincreasing. Each nonempty strip has a top right corner of degree $`w+S-2`$, proving purity. Increasing one or more of the sizes, including inserting previously absent classes at their prescribed positions, can only enlarge this ideal. In fact a given old column is now in some strip of index at most its old index, and the total size strictly after that strip cannot decrease.

## An expansion closed under restoring points

Fix two points spanning $`L`$. Apply (1) only to current classes outside the closure of these two points, continuing to rank two. Contraction keeps the two points independent. All their original companions on the line remain in this closure. Every term of the expansion has the form

```math
 t^k \prod_{i=1}^{m-2}[l_i]\,P_R ,                               \tag{3}
```

where $`k`$ is the number of original points deleted, the $`l_i`$ are successive contracted class sizes, and $`R`$ is the final weighted matroid of rank two. All deleted or contracted elements were originally outside $`L`$, even when a current class includes several of them. The choices and the number $`k`$ do not depend on any variable multiplicity. Each term has top degree $`r`$ equal to the size of the weighted ground set minus $`m`$.

For any term, choose an original representative $`x_i`$ of each contracted class and let $`D`$ be the set of deleted original points. The ordered representatives together with the two fixed points form a basis of $`N`$. Delete any subset $`D'\subseteq D`$ **first**, then contract $`x_1,\ldots,x_{m-2}`$ in order. Each deletion can be made one point at a time because the initial matroid is simple before introducing multiplicities on the line. The surviving basis ensures rank is preserved. The contractions are still outside the required closure by independence.

To check the resulting sizes, put $`F_i=\operatorname{cl}_N\{x_1,\ldots,x_i\}`$. The class contracted at step $`i`$ consists of exactly the retained points of $`F_i\setminus F_{i-1}`$. This also describes the sizes in the original term when $`D'=D`$. A point later deleted could not have been in an earlier contracted class. Restriction commutes with contracting the retained representatives. Thus the final rank-two matroid is the restriction of a single common contraction, with its surviving classes counted with their retained multiplicities.

Restore one member of $`D`$ at a time. Each restoration increases exactly one factor length in the product, increases one class size at the end, or inserts a new class at the end. Use the same order of final classes throughout, taken from the common contraction and with one of the two fixed points as distinguished class. The rank-two families (2) and the boxes for the bracket factors then give pure ideals

```math
 \mathcal D_0\supseteq\mathcal D_1\supseteq\cdots\supseteq\mathcal D_k,
 \qquad\text{top degree of }\mathcal D_j=r-j.                  \tag{4}
```

Here $`j`$ is the number still deleted. Their degree polynomials $`Q_j`$ have the property that every $`t^jQ_j`$ is a term in some expansion (3) and $`t^k Q_k`$ is the given term. The terms and their restorations are chosen uniformly in all multiplicities. Different chains can use different realizations of the same lower term.

## Removing the shifts

Average the finitely many possible expansions, including positive weight for every choice of branching rule, using rational weights. Each term in (3) now has a positive rational coefficient. Terms can be kept separate by their discrete branch records even if some polynomials agree. The common indexing is independent of the weights on $`L`$.

Take a positive coefficient $`\lambda`$ on a shifted term $`t^k Q_k`$, starting at the largest shift. Choose its chain (4). On a fresh alphabet of $`n`$ variables take all monomials of degrees through $`k`$. For a monomial $`z`$ of degree $`j`$ in this alphabet include all $`zv`$ for $`v\in\mathcal D_j`$. Nesting makes this an order ideal. Every monomial extends within its own layer to degree $`r`$, so the ideal is pure. Its polynomial is

```math
 \sum_{j=0}^k b_j(n)t^j Q_j,\qquad b_j(n)=\binom{n+j-1}j .
```

Take this pure polynomial with coefficient $`\lambda/b_k(n)`$. This accounts for the entire chosen term at shift $`k`$. At each smaller shift subtract $`\lambda b_j(n)/b_k(n)`$ from the available coefficient on one occurrence of the corresponding lower term. For sufficiently large $`n`$ all those coefficients remain strictly positive, since every indicated ratio tends to zero. This choice uses only the current rational coefficients and the shifts.

Continue through the finite list in decreasing order of shift. All terms at shift zero are already pure by boxes and (2). The resulting positive rational coefficients sum to one by the constant term. They work simultaneously for all choices of multiplicities, as required.
