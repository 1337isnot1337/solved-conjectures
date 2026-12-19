# Projected sums and carries for mixed digit encodings

[ProofAtlas rank 374](https://www.proofatlas.ai/open-problems/#problem-erdos-turan-conjecture-on-additive-bases) · [Erdős problem 28](https://www.erdosproblems.com/28) · [Issue 379](https://github.com/1337isnot1337/solved-conjectures/issues/379)

**Scope.** This is a necessary condition on a construction, not a resolution of Erdős–Turán. It treats the [pruned field stage](https://github.com/1337isnot1337/solved-conjectures/issues/379#issuecomment-7606709714) and the mixed-coordinate gap in the [separable estimate](https://github.com/1337isnot1337/solved-conjectures/issues/379#issuecomment-7606848457). A single coded operand may now depend arbitrarily on the entire field point. The decoder still gets only a projection of the sum, with a quantified allowance for further information.

## 1. The obstruction

Let $`p`$ be an odd prime, $`Q=p^d`$, and $`U`$ the union of one to three parabolas

```math
 \{(x,a x^2):x\in\mathbb F_Q\},\qquad a\ne0,
```

with distinct coefficients. This includes the three branches used for coverage in [Astronage, Lemma 2.1](https://hexagonmath.org/pdf/2612.00888v1), following Tang. The square-class argument there also works over odd extension fields with sufficiently many nonsquares. The obstruction does not require these branches to cover.

Assign each $`u\in U`$ a code $`E(u)\in\mathbb Z/Q^2\mathbb Z`$. Suppose every cyclic sum has at most $`K`$ ordered representations by coded operands, counting the original labels even for repeated codes. This is necessary up to a constant factor for injective integer stages in intervals of length $`O(Q^2)`$ with bounded self counts, by grouping integer sums modulo $`Q^2`$.

Choose **any** surjective prime-field linear projection $`\pi:\mathbb F_Q^2\to\mathbb F_p^i`$ with $`1\le i\le d`$. Suppose a table, given $`\pi(u+v)`$, lists possibilities for

```math
 E(u)+E(v)\pmod {p^i}.
```

Let $`L`$ be the average list length over the $`p^i`$ possible inputs. If the table is correct on a fraction $`\eta\gt0`$ of all ordered pairs in $`U^2`$, then

```math
 \boxed{\quad L\ \ge\ c\,\eta^4 K^{-1/8} 2^{(i-1)/56}.\quad}             \qquad (1)
```

Here $`c\gt0`$ is absolute, independent even of $`p`$. In fact the same bound holds for a table predicting the projection from the cyclic residue, since only the total number of allowed joint outputs matters.

* Selecting one representation for each of $`\theta Q^2`$ different field targets gives $`\eta\ge\theta/9`$. The theorem does not require all representations of those targets to work.
* If the decoder can choose among $`B`$ lists of length $`H`$ for each projected target, even using the full field sum to make the choice, take their union. If each encoded summand may also be adjusted by an element of a common residue set $`J`$, subtract $`J+J`$ from the lists. The left side of (1) may then be replaced by $`BH|J+J|`$, assuming the cap for the original codes.
* In particular, reading the entire horizontal coordinate and sublinearly many additional bits in $`d`$ cannot suffice with bounded lists and bounded corrections at fixed positive success and bounded $`K`$. A decoder allowed unrestricted dependence on both coordinates of the target is outside this conclusion.

## 2. Two marginal bounds

Write $`m=p^i`$, $`N=|U|`$ and let $`X(u)=\pi(u)`$, $`Y(u)=E(u)\bmod m`$. For independent uniform $`u,v`$ we have

```math
 \Pr[X(u)=X(v)]\le C/m,\qquad
 \max_z\Pr[Y(u)+Y(v)=z]\le K/m,                              \qquad (2)
```

with $`C=10`$. In the second inequality, at most $`Q^2/m`$ full residues lift one low residue, and $`N\ge Q`$.

For the first inequality, use the trace pairing to write each nontrivial character pulled back by $`\pi`$ as $`(x,y)\mapsto\psi(bx+cy)`$ for a fixed nontrivial additive character $`\psi`$ of the field and $`(b,c)\ne(0,0)`$. The complete sum on each branch is zero if $`c=0`$ and has magnitude $`\sqrt Q`$ otherwise. Indeed, in the squared magnitude group pairs by their difference $`h`$. The linear coefficient in the inner sum is $`2cah`$, so only $`h=0`$ contributes. Since the branches meet at the origin, one can use a bound $`3\sqrt Q+2`$ for the sum over the union. More precisely, if there are $`j`$ branches, the normalized magnitude is at most

```math
 \frac{j\sqrt Q+j-1}{jQ-j+1}\le\frac{3}{\sqrt Q}
```

for $`Q\ge3`$. Character orthogonality now bounds the collision probability by $`1/m+9/Q`$.

The remaining proof uses only (2), so it also applies to other stages with these bounds. In particular neither marginal must label the points injectively.

## 3. A dense relation gives a set of small difference size

Let $`Z=(X,Y)`$, and let $`D\subseteq\mathbb F_p^i\times\mathbb Z/m\mathbb Z`$ consist of the allowed joint outputs. Thus $`|D|=mL`$. Join two copies of $`U`$ by an edge when $`Z(u)+Z(v)\in D`$. The density is at least $`\eta`$.

There is a subset $`S`$ of the left copy of size at least $`\eta N/4`$ such that every ordered pair of its vertices is connected by at least $`\eta^5 N^3/2^{14}`$ walks of length four. To see this, call an ordered pair of left vertices bad when they have fewer than $`\eta^2 N/64`$ common neighbors. Take the neighborhood of a uniform right vertex and let $`h`$ be its size, $`b`$ the number of bad ordered pairs in it. Then $`\mathbb E h^2\ge\eta^2N^2`$ and $`\mathbb E b\le\eta^2N^2/64`$. Choose an outcome with $`h^2-32b\ge\eta^2N^2/2`$. Delete from this neighborhood all vertices with more than $`h/4`$ bad partners there. At most $`h/8`$ are deleted and $`h\ge\eta N/2`$. Each two retained vertices have at least $`h/2`$ common good partners in the original neighborhood. For each such middle vertex the two right vertices on the walk can be chosen independently. This proves the walk bound.

Put $`T=Z(S)`$ as a set. For a fixed pair of endpoints, each walk gives four successive edge sums in $`D`$. Their alternating sum is the difference of the endpoint labels. The four sums and the first endpoint recover the three internal labels by successive subtraction. If $`n_x`$ counts the original vertices with first coordinate $`x`$, the sum of squares of the multiplicities of these four-tuples is at most

```math
 \left(\sum_x n_x^2\right)^3 \le (CN^2/m)^3.
```

Indeed two walks producing the same tuple agree in all three internal first coordinates. By Cauchy–Schwarz the walks give at least $`\eta^{10}m^3/(2^{28}C^3)`$ distinct tuples. Tuples for different differences are disjoint. Comparing with $`|D|^4`$ gives

```math
 |T-T|\le 2^{28} C^3 \eta^{-10} L^4 m .
```

By the first bound of (2) and Cauchy–Schwarz again, $`|X(S)|\ge\eta^2m/(16C)`$. Thus with $`R=|T-T|/|T|`$ we have

```math
 R\le 2^{32} C^4 \eta^{-12}L^4 .                              \qquad (3)
```

This is a weighted variant of the usual Balog–Szemerédi–Gowers path argument. Counting label collisions instead of assuming an injective graph permits mixed codes.

## 4. Comparing scalar dilates

Use $`t\cdot T`$ for scalar multiplication and $`2T=T+T`$ for a sumset. Set $`D_t=|T-t\cdot T|/|T|`$. We record the short binary argument in the spirit of [Bukh](https://arxiv.org/abs/0711.1610) and [Sanders, Theorem 1.3](https://combinatorialpress.com/article/ojac/vol13/170.pdf). Sanders treats approximate homomorphisms for injections. Here we use a relation and the marginal bounds (2).

The [Plünnecke–Ruzsa inequality, Petridis, Theorem 1.2](https://arxiv.org/pdf/1101.3507#page=2) gives $`|T-2T|\le R^3|T|`$ by taking starting set $`T`$ and summand $`-T`$. For clarity, one can take a nonempty subset $`W\subseteq T`$ of minimal growth by $`-T`$, with $`|W-T|\le R|W|`$ and $`|W-2T|\le R^2|W|`$, and apply Ruzsa's triangle inequality through $`W`$. Thus $`D_1=R`$, $`D_2\le R^3`$. For $`t\ge1`$,

```math
 D_{2t}\le D_2 D_t,\qquad D_{2t+1}\le R^3 D_{2t}.
```

For the first inequality take the intermediate set $`2\cdot T`$ in the triangle inequality. Doubling is bijective on both odd groups. For the second, contain the difference in $`(T-T)-(2t)\cdot T`$ and use the intermediate set $`T`$. Start with $`D_2\le R^3`$ and $`D_3\le R^6`$ and then append each further binary digit at cost at most $`R^6`$. Thus

```math
 D_p\le R^{6\lfloor\log_2 p\rfloor}.                       \qquad (4)
```

To bound the same quantity from below, all ordered pairs of members of $`S`$ together have probability at least $`\eta^2/16`$ in the original sampling. Each residue of $`p(Y(u)+Y(v))`$ has probability at most $`pK/m`$. Hence

```math
 |p\cdot Y(S)|\ge\frac{\eta}{4}\sqrt{\frac{m}{pK}}.
```

Multiplication by $`p`$ kills the first coordinate. For each first coordinate of $`T`$, fix one point there and subtract $`p\cdot T`$. These disjoint fibers give

```math
 |T-p\cdot T|\ge |X(S)|\,|p\cdot Y(S)|.
```

Since $`|T|\le|T-T|`$, (4) implies

```math
 \frac{\eta^3}{64C}\sqrt{\frac{m}{pK}}
 \le \frac{|T-T|}{m}\,R^{6\lfloor\log_2 p\rfloor}
 \le (2^{32} C^4 \eta^{-12}L^4)^{1+6\lfloor\log_2 p\rfloor}.
```

Taking roots and using $`1+6\lfloor\log_2 p\rfloor\le 7\log_2 p`$ gives (1). In detail, with $`h=1+6\lfloor\log_2 p\rfloor`$, the powers of $`\eta`$ and $`K`$ in the resulting lower bound are $`3+3/(4h)`$ and $`-1/(8h)`$. We may weaken these to $`4`$ and $`-1/8`$ since $`\eta\le1`$ and $`K\ge1`$.

## 5. Checks and sources

The source statement is [Erdős and Turán, 1941, p. 215, (2)](https://old.renyi.hu/~p_erdos/1944-02.pdf#page=5). Passing to nonnegative integers is harmless by translation. Ordered and unordered counts differ by at most a factor of two. [Li and Zhang](https://arxiv.org/abs/2605.30922) treat density thresholds. [Astronage](https://hexagonmath.org/2612.00888v1) gives a thin basis with sublogarithmic representation counts. The stage above uses the three-parabola ingredient over extension fields. It does not assume Astronage's integer construction has a fixed-characteristic tower.

The [issue search record](https://github.com/1337isnot1337/solved-conjectures/issues/379#issuecomment-7717215060) explains two apparent prior claims. Further searches for bounded representations, carry lists, sums of dilates and approximate homomorphisms located the cited methods. The check included the project branches, issue and PR history, Erdős page and forum, recent arXiv and DataCite deposits, Hexagon, Palomar, Formal Conjectures, Omega, Principia, Open Math Agents, Formalpedia, the available personal and prize repositories and previously screened venue indexes. I found no established general solution. This is a bounded search. OpenAlex W7163002080 returned no citing works, Semantic Scholar throttled the request and the Ulam PDF was unavailable.

Written by OpenAI Codex for Cinna Davis's project on 14 December 2026. Direct mathematical checks only. No independent review, Lean verification or external refereeing.
