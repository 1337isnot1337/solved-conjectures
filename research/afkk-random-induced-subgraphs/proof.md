# A random induced subgraph can preserve the full independence number

Let $`\alpha(G)`$ be the maximum cardinality of an independent set in a finite simple graph $`G`$. For a number $`0<p\le 1`$ let $`W_p`$ contain each vertex independently with probability $`p`$.

**Theorem.** For every fixed $`p`$ in this range there are graphs $`G_j`$ with $`n_j=|V(G_j)|\to\infty`$ such that

```math
\alpha(G_j)\ge \frac{p}{4096}n_j,\qquad
\Pr\!\left[\alpha(G_j[W_p])=\alpha(G_j)\right]
\ge 1-2^{-(j+8)^3}.
```

For fixed $`p`$ we have $`\log n_j=O_p(j^2)`$, so the failure probability decays faster than every fixed inverse power of $`n_j`$. In particular even the expected **unnormalized** loss tends to zero.

For $`p=1/2`$ this disproves the independent sampling gap proposed by Alon, Friedgut, Kalai and Kindler in [Conjecture 2.9](https://arxiv.org/pdf/2208.06858v2#page=7). We give the consequences for their Conjectures 2.8 and 5.1 at the end.

## 1. The construction in one paragraph

Take many copies of the previous graph. Add cliques that jointly specify one copy to discard. An independent set pays for at least one whole copy, either by discarding the specified copy or by leaving a whole group of cliques unused. If a single copy fails under random vertex deletion, we want to specify that copy. To express the choice economically, encode the copies by quadratic polynomials. The cliques specify the polynomial through local conditions. A vertex in a copy checks agreement at just one randomly assigned argument. This excludes the specified copy entirely while thinning any other copy very little. The probability of two bad copies is quadratic in the preceding failure bound, and the number of new vertices relative to the old ones is summable over the levels.

## 2. A single step

Start from a fixed graph $`F`$ on $`n`$ vertices with $`\alpha(F)=K\ge1`$. Suppose

```math
\Pr\!\left[\alpha(F[W_{p_0}])\lt K\right]\le\eta .
```

Choose integers $`q\ge2`$, $`m\ge3`$, $`s\ge1`$, and a new retention probability $`p_1`$ satisfying $`p_1(1-2/m)\ge p_0`$. Here $`p_0,p_1`$ denote the two probabilities for this one step.

Write $`D=\{0,\ldots,q-1\}`$. Take $`L=q^3`$ disjoint copies $`F_P`$, indexed by the distinct integer polynomials

```math
P(x)=a+bx+cx^2,\qquad (a,b,c)\in D^3.
```

There are no edges between copies. Mark each vertex of every copy with a number from $`\{1,\ldots,m\}`$. We will choose the marks later.

### Additional cliques

Add $`m+1`$ groups named $`A,B_1,\ldots,B_m`$. Each group consists of $`K`$ disjoint slots. Each slot is a clique, with $`s`$ vertices for every allowed label of the group. Use the following labels.

- In $`A`$ the labels are pairs $`(a,b)\in D^2`$.
- In $`B_x`$ they are pairs $`(d,c)`$ with $`0\le d\le (x+1)(q-1)`$ an integer and $`c\in D`$.

In addition to the edges within slots, put edges between the following pairs of vertices.

1. In different slots of the same group, join vertices whose labels differ.
2. Between $`A`$ and $`B_x`$, join labels $`(a,b)`$ and $`(d,c)`$ when $`d\ne a+bx`$.
3. Between $`B_x`$ and $`B_y`$ for $`x\ne y`$, join labels whose second coordinates differ.
4. For each vertex of $`F_P`$ marked $`x`$, join it to every vertex of $`B_x`$ with label $`(d,c)`$ satisfying $`d+cx^2=P(x)`$.

There are no other edges beyond these and the original edges in each copy. Call the resulting graph $`G`$. The number of labels summed over the groups is

```math
Q=q^2+\sum_{x=1}^m q\big((x+1)(q-1)+1\big)\le q^2(m+1)^2.
```

Thus $`|V(G)|=Ln+KsQ`$.

### Deterministic upper bound

For **every** choice of marks,

```math
\alpha(G)\le (L+m)K.
```

Indeed each group contributes at most $`K`$ vertices. If a group is unused we have the bound even when all copies contribute $`K`$. Otherwise all groups are represented. Rule 1 gives one label per group, even if some slots are empty. Rules 2 and 3 show that for some $`(a,b,c)\in D^3`$ the labels are $`(a,b)`$ in $`A`$ and $`(a+bx,c)`$ in each $`B_x`$. These specify a polynomial $`T(x)=a+bx+cx^2`$. Rule 4 excludes **every** vertex of $`F_T`$, since the group for its mark is represented. Thus the copies contribute at most $`(L-1)K`$, which gives the same bound.

### Lower bound after random deletion

Choose all marks independently and uniformly, independently also of retention at probability $`p_1`$. For a fixed pair $`P\ne T`$ keep in $`F_P`$ only retained vertices marked at arguments $`x`$ with $`P(x)\ne T(x)`$. Each vertex survives independently with probability

```math
p_1\left(1-\frac{\#\{x\in\{1,\ldots,m\}:P(x)=T(x)\}}{m}\right)
\ge p_1(1-2/m)\ge p_0 .
```

Here the difference of distinct polynomials has at most two roots. By monotonicity the probability that these survivors fail to contain an independent set of size $`K`$ is at most $`\eta`$.

Call a copy $`F_P`$ bad if it fails this test for **some** $`T\ne P`$. A union bound gives probability at most $`(L-1)\eta`$. Badness for different copies is independent, since each event uses only the marks and the retained vertices in its own copy. We never need independence between tests using different $`T`$ in the same copy. Consequently

```math
\Pr(\text{at least two bad copies})
\le \binom{L}{2}(L-1)^2\eta^2 \le L^4\eta^2 .
```

The probability that some slot lacks a retained representative of some allowed label is at most $`KQ(1-p_1)^s`$.

Outside these two failure events, choose $`T`$ to index the unique bad copy if there is one, and choose any $`T`$ otherwise. In every slot take a retained representative of the label prescribed by $`T`$. These choices are compatible. From each of the other $`L-1`$ copies take a size-$`K`$ independent set among its survivors for $`T`$. Rule 4 gives no conflicts with the chosen representatives. We have obtained $`(L+m)K`$ independent retained vertices.

The probability bound to this point averages over marks and retention. Hence some **fixed** marking has conditional failure probability at most

```math
L^4\eta^2+KQ(1-p_1)^s. \tag{1}
```

Whenever this is less than one, the deterministic upper bound is attained in $`G`$ itself, so $`\alpha(G)=(L+m)K`$. Only the retained vertices are random in subsequent uses of this fixed graph.

## 3. Iteration and constants

Fix the desired $`p`$. For $`j\ge0`$ set

```math
p_j=p\left(1-\frac{1}{2(j+1)}\right),\quad
h_j=(j+8)^3,\quad
\eta_j=2^{-h_j},\quad
s_j=\lceil 4h_j/p\rceil .
```

Start with $`G_0`$ a clique of size $`s_0`$. Its independence number is 1, and the probability that it is empty after sampling at $`p_0=p/2`$ is at most $`\exp(-2h_0)\le\eta_0`$.

For $`j\ge1`$ use the single step with $`F=G_{j-1}`$, retention changing from $`p_{j-1}`$ to $`p_j`$, and

```math
q=q_j=2^{j+16},\qquad m=m_j=4j(j+1),\qquad s=s_j .
```

We have $`p_j-p_{j-1}=p/(2j(j+1))\ge 2p_j/m_j`$. Write $`K_j=\alpha(G_j)`$. We claim inductively that

```math
K_j=(q_j^3+m_j)K_{j-1},\qquad
\Pr\!\left[\alpha(G_j[W_{p_j}])\lt K_j\right]\le \eta_j .
```

For the first term of (1), we have

```math
2h_{j-1}-h_j=j^3+18j^2+102j+174\ge 12(j+16)+1
```

for $`j\ge1`$, so $`L^4\eta_{j-1}^2\le\eta_j/2`$.

For the second term, $`m_j+1\le 2^{2j+3}`$ and $`q_j^3+m_j\le2q_j^3`$. Using the preceding steps,

```math
\log_2(K_{j-1} Q)
 \le \sum_{i=1}^{j-1}\big(1+3(i+16)\big)
       +2(j+16)+2(2j+3) \le h_j-1 .
```

The middle expression is bounded by # A random induced subgraph can preserve the full independence number

Let $`\alpha(G)`$ be the maximum cardinality of an independent set in a finite simple graph $`G`$. For a number $`0<p\le 1`$ let $`W_p`$ contain each vertex independently with probability $`p`$.

**Theorem.** For every fixed $`p`$ in this range there are graphs $`G_j`$ with $`n_j=|V(G_j)|\to\infty`$ such that

```math
\alpha(G_j)\ge \frac{p}{4096}n_j,\qquad
\Pr\!\left[\alpha(G_j[W_p])=\alpha(G_j)\right]
\ge 1-2^{-(j+8)^3}.
```

For fixed $`p`$ we have $`\log n_j=O_p(j^2)`$, so the failure probability decays faster than every fixed inverse power of $`n_j`$. In particular even the expected **unnormalized** loss tends to zero.

For $`p=1/2`$ this disproves the independent sampling gap proposed by Alon, Friedgut, Kalai and Kindler in [Conjecture 2.9](https://arxiv.org/pdf/2208.06858v2#page=7). We give the consequences for their Conjectures 2.8 and 5.1 at the end.

## 1. The construction in one paragraph

Take many copies of the previous graph. Add cliques that jointly specify one copy to discard. An independent set pays for at least one whole copy, either by discarding the specified copy or by leaving a whole group of cliques unused. If a single copy fails under random vertex deletion, we want to specify that copy. To express the choice economically, encode the copies by quadratic polynomials. The cliques specify the polynomial through local conditions. A vertex in a copy checks agreement at just one randomly assigned argument. This excludes the specified copy entirely while thinning any other copy very little. The probability of two bad copies is quadratic in the preceding failure bound, and the number of new vertices relative to the old ones is summable over the levels.

## 2. A single step

Start from a fixed graph $`F`$ on $`n`$ vertices with $`\alpha(F)=K\ge1`$. Suppose

```math
\Pr\!\left[\alpha(F[W_{p_0}])\lt K\right]\le\eta .
```

Choose integers $`q\ge2`$, $`m\ge3`$, $`s\ge1`$, and a new retention probability $`p_1`$ satisfying $`p_1(1-2/m)\ge p_0`$. Here $`p_0,p_1`$ denote the two probabilities for this one step.

Write $`D=\{0,\ldots,q-1\}`$. Take $`L=q^3`$ disjoint copies $`F_P`$, indexed by the distinct integer polynomials

```math
P(x)=a+bx+cx^2,\qquad (a,b,c)\in D^3.
```

There are no edges between copies. Mark each vertex of every copy with a number from $`\{1,\ldots,m\}`$. We will choose the marks later.

### Additional cliques

Add $`m+1`$ groups named $`A,B_1,\ldots,B_m`$. Each group consists of $`K`$ disjoint slots. Each slot is a clique, with $`s`$ vertices for every allowed label of the group. Use the following labels.

- In $`A`$ the labels are pairs $`(a,b)\in D^2`$.
- In $`B_x`$ they are pairs $`(d,c)`$ with $`0\le d\le (x+1)(q-1)`$ an integer and $`c\in D`$.

In addition to the edges within slots, put edges between the following pairs of vertices.

1. In different slots of the same group, join vertices whose labels differ.
2. Between $`A`$ and $`B_x`$, join labels $`(a,b)`$ and $`(d,c)`$ when $`d\ne a+bx`$.
3. Between $`B_x`$ and $`B_y`$ for $`x\ne y`$, join labels whose second coordinates differ.
4. For each vertex of $`F_P`$ marked $`x`$, join it to every vertex of $`B_x`$ with label $`(d,c)`$ satisfying $`d+cx^2=P(x)`$.

There are no other edges beyond these and the original edges in each copy. Call the resulting graph $`G`$. The number of labels summed over the groups is

```math
Q=q^2+\sum_{x=1}^m q\big((x+1)(q-1)+1\big)\le q^2(m+1)^2.
```

Thus $`|V(G)|=Ln+KsQ`$.

### Deterministic upper bound

For **every** choice of marks,

```math
\alpha(G)\le (L+m)K.
```

Indeed each group contributes at most $`K`$ vertices. If a group is unused we have the bound even when all copies contribute $`K`$. Otherwise all groups are represented. Rule 1 gives one label per group, even if some slots are empty. Rules 2 and 3 show that for some $`(a,b,c)\in D^3`$ the labels are $`(a,b)`$ in $`A`$ and $`(a+bx,c)`$ in each $`B_x`$. These specify a polynomial $`T(x)=a+bx+cx^2`$. Rule 4 excludes **every** vertex of $`F_T`$, since the group for its mark is represented. Thus the copies contribute at most $`(L-1)K`$, which gives the same bound.

### Lower bound after random deletion

Choose all marks independently and uniformly, independently also of retention at probability $`p_1`$. For a fixed pair $`P\ne T`$ keep in $`F_P`$ only retained vertices marked at arguments $`x`$ with $`P(x)\ne T(x)`$. Each vertex survives independently with probability

```math
p_1\left(1-\frac{\#\{x\in\{1,\ldots,m\}:P(x)=T(x)\}}{m}\right)
\ge p_1(1-2/m)\ge p_0 .
```

Here the difference of distinct polynomials has at most two roots. By monotonicity the probability that these survivors fail to contain an independent set of size $`K`$ is at most $`\eta`$.

Call a copy $`F_P`$ bad if it fails this test for **some** $`T\ne P`$. A union bound gives probability at most $`(L-1)\eta`$. Badness for different copies is independent, since each event uses only the marks and the retained vertices in its own copy. We never need independence between tests using different $`T`$ in the same copy. Consequently

```math
\Pr(\text{at least two bad copies})
\le \binom{L}{2}(L-1)^2\eta^2 \le L^4\eta^2 .
```

The probability that some slot lacks a retained representative of some allowed label is at most $`KQ(1-p_1)^s`$.

Outside these two failure events, choose $`T`$ to index the unique bad copy if there is one, and choose any $`T`$ otherwise. In every slot take a retained representative of the label prescribed by $`T`$. These choices are compatible. From each of the other $`L-1`$ copies take a size-$`K`$ independent set among its survivors for $`T`$. Rule 4 gives no conflicts with the chosen representatives. We have obtained $`(L+m)K`$ independent retained vertices.

The probability bound to this point averages over marks and retention. Hence some **fixed** marking has conditional failure probability at most

```math
L^4\eta^2+KQ(1-p_1)^s. \tag{1}
```

Whenever this is less than one, the deterministic upper bound is attained in $`G`$ itself, so $`\alpha(G)=(L+m)K`$. Only the retained vertices are random in subsequent uses of this fixed graph.

## 3. Iteration and constants

Fix the desired $`p`$. For $`j\ge0`$ set

```math
p_j=p\left(1-\frac{1}{2(j+1)}\right),\quad
h_j=(j+8)^3,\quad
\eta_j=2^{-h_j},\quad
s_j=\lceil 4h_j/p\rceil .
```

Start with $`G_0`$ a clique of size $`s_0`$. Its independence number is 1, and the probability that it is empty after sampling at $`p_0=p/2`$ is at most $`\exp(-2h_0)\le\eta_0`$.

For $`j\ge1`$ use the single step with $`F=G_{j-1}`$, retention changing from $`p_{j-1}`$ to $`p_j`$, and

```math
q=q_j=2^{j+16},\qquad m=m_j=4j(j+1),\qquad s=s_j .
```

We have $`p_j-p_{j-1}=p/(2j(j+1))\ge 2p_j/m_j`$. Write $`K_j=\alpha(G_j)`$. We claim inductively that

```math
K_j=(q_j^3+m_j)K_{j-1},\qquad
\Pr\!\left[\alpha(G_j[W_{p_j}])\lt K_j\right]\le \eta_j .
```

For the first term of (1), we have

```math
2h_{j-1}-h_j=j^3+18j^2+102j+174\ge 12(j+16)+1
```

for $`j\ge1`$, so $`L^4\eta_{j-1}^2\le\eta_j/2`$.

For the second term, $`m_j+1\le 2^{2j+3}`$ and $`q_j^3+m_j\le2q_j^3`$. Using the preceding steps,

```math
\log_2(K_{j-1} Q)
 \le \sum_{i=1}^{j-1}\big(1+3(i+16)\big)
       +2(j+16)+2(2j+3) \le h_j-1 .
```

2j^2+56j+40`$. Since # A random induced subgraph can preserve the full independence number

Let $`\alpha(G)`$ be the maximum cardinality of an independent set in a finite simple graph $`G`$. For a number $`0<p\le 1`$ let $`W_p`$ contain each vertex independently with probability $`p`$.

**Theorem.** For every fixed $`p`$ in this range there are graphs $`G_j`$ with $`n_j=|V(G_j)|\to\infty`$ such that

```math
\alpha(G_j)\ge \frac{p}{4096}n_j,\qquad
\Pr\!\left[\alpha(G_j[W_p])=\alpha(G_j)\right]
\ge 1-2^{-(j+8)^3}.
```

For fixed $`p`$ we have $`\log n_j=O_p(j^2)`$, so the failure probability decays faster than every fixed inverse power of $`n_j`$. In particular even the expected **unnormalized** loss tends to zero.

For $`p=1/2`$ this disproves the independent sampling gap proposed by Alon, Friedgut, Kalai and Kindler in [Conjecture 2.9](https://arxiv.org/pdf/2208.06858v2#page=7). We give the consequences for their Conjectures 2.8 and 5.1 at the end.

## 1. The construction in one paragraph

Take many copies of the previous graph. Add cliques that jointly specify one copy to discard. An independent set pays for at least one whole copy, either by discarding the specified copy or by leaving a whole group of cliques unused. If a single copy fails under random vertex deletion, we want to specify that copy. To express the choice economically, encode the copies by quadratic polynomials. The cliques specify the polynomial through local conditions. A vertex in a copy checks agreement at just one randomly assigned argument. This excludes the specified copy entirely while thinning any other copy very little. The probability of two bad copies is quadratic in the preceding failure bound, and the number of new vertices relative to the old ones is summable over the levels.

## 2. A single step

Start from a fixed graph $`F`$ on $`n`$ vertices with $`\alpha(F)=K\ge1`$. Suppose

```math
\Pr\!\left[\alpha(F[W_{p_0}])\lt K\right]\le\eta .
```

Choose integers $`q\ge2`$, $`m\ge3`$, $`s\ge1`$, and a new retention probability $`p_1`$ satisfying $`p_1(1-2/m)\ge p_0`$. Here $`p_0,p_1`$ denote the two probabilities for this one step.

Write $`D=\{0,\ldots,q-1\}`$. Take $`L=q^3`$ disjoint copies $`F_P`$, indexed by the distinct integer polynomials

```math
P(x)=a+bx+cx^2,\qquad (a,b,c)\in D^3.
```

There are no edges between copies. Mark each vertex of every copy with a number from $`\{1,\ldots,m\}`$. We will choose the marks later.

### Additional cliques

Add $`m+1`$ groups named $`A,B_1,\ldots,B_m`$. Each group consists of $`K`$ disjoint slots. Each slot is a clique, with $`s`$ vertices for every allowed label of the group. Use the following labels.

- In $`A`$ the labels are pairs $`(a,b)\in D^2`$.
- In $`B_x`$ they are pairs $`(d,c)`$ with $`0\le d\le (x+1)(q-1)`$ an integer and $`c\in D`$.

In addition to the edges within slots, put edges between the following pairs of vertices.

1. In different slots of the same group, join vertices whose labels differ.
2. Between $`A`$ and $`B_x`$, join labels $`(a,b)`$ and $`(d,c)`$ when $`d\ne a+bx`$.
3. Between $`B_x`$ and $`B_y`$ for $`x\ne y`$, join labels whose second coordinates differ.
4. For each vertex of $`F_P`$ marked $`x`$, join it to every vertex of $`B_x`$ with label $`(d,c)`$ satisfying $`d+cx^2=P(x)`$.

There are no other edges beyond these and the original edges in each copy. Call the resulting graph $`G`$. The number of labels summed over the groups is

```math
Q=q^2+\sum_{x=1}^m q\big((x+1)(q-1)+1\big)\le q^2(m+1)^2.
```

Thus $`|V(G)|=Ln+KsQ`$.

### Deterministic upper bound

For **every** choice of marks,

```math
\alpha(G)\le (L+m)K.
```

Indeed each group contributes at most $`K`$ vertices. If a group is unused we have the bound even when all copies contribute $`K`$. Otherwise all groups are represented. Rule 1 gives one label per group, even if some slots are empty. Rules 2 and 3 show that for some $`(a,b,c)\in D^3`$ the labels are $`(a,b)`$ in $`A`$ and $`(a+bx,c)`$ in each $`B_x`$. These specify a polynomial $`T(x)=a+bx+cx^2`$. Rule 4 excludes **every** vertex of $`F_T`$, since the group for its mark is represented. Thus the copies contribute at most $`(L-1)K`$, which gives the same bound.

### Lower bound after random deletion

Choose all marks independently and uniformly, independently also of retention at probability $`p_1`$. For a fixed pair $`P\ne T`$ keep in $`F_P`$ only retained vertices marked at arguments $`x`$ with $`P(x)\ne T(x)`$. Each vertex survives independently with probability

```math
p_1\left(1-\frac{\#\{x\in\{1,\ldots,m\}:P(x)=T(x)\}}{m}\right)
\ge p_1(1-2/m)\ge p_0 .
```

Here the difference of distinct polynomials has at most two roots. By monotonicity the probability that these survivors fail to contain an independent set of size $`K`$ is at most $`\eta`$.

Call a copy $`F_P`$ bad if it fails this test for **some** $`T\ne P`$. A union bound gives probability at most $`(L-1)\eta`$. Badness for different copies is independent, since each event uses only the marks and the retained vertices in its own copy. We never need independence between tests using different $`T`$ in the same copy. Consequently

```math
\Pr(\text{at least two bad copies})
\le \binom{L}{2}(L-1)^2\eta^2 \le L^4\eta^2 .
```

The probability that some slot lacks a retained representative of some allowed label is at most $`KQ(1-p_1)^s`$.

Outside these two failure events, choose $`T`$ to index the unique bad copy if there is one, and choose any $`T`$ otherwise. In every slot take a retained representative of the label prescribed by $`T`$. These choices are compatible. From each of the other $`L-1`$ copies take a size-$`K`$ independent set among its survivors for $`T`$. Rule 4 gives no conflicts with the chosen representatives. We have obtained $`(L+m)K`$ independent retained vertices.

The probability bound to this point averages over marks and retention. Hence some **fixed** marking has conditional failure probability at most

```math
L^4\eta^2+KQ(1-p_1)^s. \tag{1}
```

Whenever this is less than one, the deterministic upper bound is attained in $`G`$ itself, so $`\alpha(G)=(L+m)K`$. Only the retained vertices are random in subsequent uses of this fixed graph.

## 3. Iteration and constants

Fix the desired $`p`$. For $`j\ge0`$ set

```math
p_j=p\left(1-\frac{1}{2(j+1)}\right),\quad
h_j=(j+8)^3,\quad
\eta_j=2^{-h_j},\quad
s_j=\lceil 4h_j/p\rceil .
```

Start with $`G_0`$ a clique of size $`s_0`$. Its independence number is 1, and the probability that it is empty after sampling at $`p_0=p/2`$ is at most $`\exp(-2h_0)\le\eta_0`$.

For $`j\ge1`$ use the single step with $`F=G_{j-1}`$, retention changing from $`p_{j-1}`$ to $`p_j`$, and

```math
q=q_j=2^{j+16},\qquad m=m_j=4j(j+1),\qquad s=s_j .
```

We have $`p_j-p_{j-1}=p/(2j(j+1))\ge 2p_j/m_j`$. Write $`K_j=\alpha(G_j)`$. We claim inductively that

```math
K_j=(q_j^3+m_j)K_{j-1},\qquad
\Pr\!\left[\alpha(G_j[W_{p_j}])\lt K_j\right]\le \eta_j .
```

For the first term of (1), we have

```math
2h_{j-1}-h_j=j^3+18j^2+102j+174\ge 12(j+16)+1
```

for $`j\ge1`$, so $`L^4\eta_{j-1}^2\le\eta_j/2`$.

For the second term, $`m_j+1\le 2^{2j+3}`$ and $`q_j^3+m_j\le2q_j^3`$. Using the preceding steps,

```math
\log_2(K_{j-1} Q)
 \le \sum_{i=1}^{j-1}\big(1+3(i+16)\big)
       +2(j+16)+2(2j+3) \le h_j-1 .
```

(1-p_j)^{s_j}\le\exp(-2h_j)\le 2^{-2h_j}`$, the second term is also at most $`\eta_j/2`$. This completes the induction, including the existence of fixed marks at every step.

### The independence ratio

The vertex count from the single step gives

```math
\frac{n_j}{K_j}
\le\frac{n_{j-1}}{K_{j-1}}+\frac{s_j(m_j+1)^2}{q_j}.
```

The increments are summable. For the stated constant, use $`p s_0\le2049`$ and $`p s_j\le5h_j`$ to get

```math
\frac{p n_j}{K_j}
\le 2049+\frac5{2^{16}}\sum_{i=1}^\infty
\frac{(i+8)^3(4i(i+1)+1)^2}{2^i}
=2049+\frac{5\cdot 12471466}{65536}\lt4096 .
```

For instance the series evaluation follows by expanding the degree-seven numerator $`f(i)`$ as $`\sum_{k=0}^7\Delta^k f(0)\binom{i}{k}`$ and using $`\sum_{i\ge0}2^{-i}\binom{i}{k}=2`$, then subtracting $`f(0)`$.

Finally $`K_j\to\infty`$ and $`\log K_j=O(j^2)`$ by the product formula. This gives the claimed growth bound for $`n_j`$. Increasing retention from $`p_j`$ to $`p`$ can only improve the success probability, proving the theorem.

## 4. Consequences for the three graph conjectures

Set $`p=1/2`$ and put $`a=1/8192`$. We can fix the independence ratio **exactly** at $`a`$. Enlarge $`G_j`$ to $`N_j=8192 K_j`$ vertices by adding a clique whose vertices are adjacent to all old vertices. Any independent set using a new vertex has size one. The enlarged graph $`H_j`$ still has independence number $`K_j`$ and its chance of retaining that number is at least as large. In particular

```math
0\le K_j-\mathbb E\,\alpha(H_j[W_{1/2}])
\le K_j\eta_j\longrightarrow0 .
```

- **Conjecture 2.9.** A uniformly random vertex subset is exactly this retention model. The proposed strictly positive gap in expected independence number divided by $`N_j`$ fails at $`a`$.
- **Conjecture 2.8.** Take the singleton partition and the independent fair sampling law, the special case identified by the authors immediately before 2.9. This also rules out the stronger gap. Even if strict positive correlation is desired, one can replace independent sampling with probability $`1/N_j^2`$ by a common fair coin selecting all or no vertices. This preserves fair marginals and changes the expected independence number by at most $`K_j/N_j^2`$. Conditioning on the random retention probability in $`\{0,1/2,1\}`$ gives a product measure. Increasing events are positively associated within each such measure and their conditional probabilities increase together with the retention probability. Distinct inclusion indicators now have strictly positive covariance.
- **Conjecture 5.1.** Suppose its constants $`B,\tau,\delta,\epsilon`$ existed for this exact $`a`$. Every maximum independent set belongs to one of the at most $`2^{\delta N_j}`$ parts. For a given part the random set must meet each of $`\tau N_j`$ disjoint blockers of size $`B`$ if it is to contain any member of that part. The probability of containing a maximum independent set is therefore at most

```math
2^{\delta N_j}(1-2^{-B})^{\lfloor\tau N_j\rfloor}
\le \exp\!\left((\delta\ln2-\tau 2^{-B})N_j+2^{-B}\right)
\longrightarrow0 ,
```

since $`\delta\lt\tau 4^{-B}`$. This contradicts the probability tending to one. Only the maximum sets were needed from the proposed partition of near-maximum maximal independent sets.

These are three implications of a single construction. The graphs are general graphs. No corresponding claim is made about Hamming powers of Kneser graphs, the success probabilities in Levine's original game, or the size of the smallest deterministic transversal of the maximum independent sets.
