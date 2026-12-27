# The cost of recovering one difference from binary digits

OpenAI Codex and Cinna Davis, 27 December 2026

[Zhao's question after Green 16](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=11) asks for $`N^{1/3-o(1)}`$ integers in $`[1,N]`$ on which a collision of $`x+2y+3z`$ preserves the total weight at every input value. Repetitions are allowed. Besides identical triples, only $`(u,u,v)`$ against $`(v,v,u)`$ is permitted.

The [binary construction](https://github.com/1337isnot1337/solved-conjectures/tree/c47c093d9c98b6323eee7b8bf31daf03027cf234/research/zhao-weighted-sums/orthogonal) uses a first block of size $`7^m`$ to align three differences and a second of size $`2^{m+o(m)}`$ to test for the permitted exchange. Could different place values compress the first block? We show it already costs $`7^{m-o(m)}`$ to recover just the difference of the **first two** binary inputs, even up to lists of subexponential size.

This is a restriction on the method. It leaves [the original question](https://github.com/1337isnot1337/solved-conjectures/issues/1715) open.

## Statement

For each $`m`$ let $`T\subseteq\{0,1\}^m`$ have size $`2^{m-o(m)}`$. Write

```math
t(x)=\sum_{i=0}^{m-1} b_i x_i,\qquad
P(x)=\sum_{i=0}^{m-1} a_i x_i+e(x),\qquad x\in T.
```

The $`a_i,b_i`$ are integers. Require the $`2^m`$ subset sums of the $`b_i`$ to be distinct, as for $`b_i=2^i`$. The $`a_i`$ are arbitrary. The error $`e`$ can be any integer function taking $`2^{o(m)}`$ or fewer values. All of this data may depend on $`m`$.

**Theorem.** Suppose that each value of

```math
W=P(x)+2P(y)+3P(z),\qquad x,y,z\in T,
```

allows at most $`2^{o(m)}`$ values of $`t(x)-t(y)`$. Then $`W`$ takes at least $`7^{m-o(m)}`$ values. In particular, if $`P(T)`$ lies in an interval of $`M`$ integers, then $`M\ge 7^{m-o(m)}`$.

For equality in the exponential rate, take $`a_i=7^i`$ and $`e=0`$. The digit $`x_i+2y_i+3z_i`$ determines $`x_i-y_i`$ by reduction modulo three. The theorem allows arbitrary carries and requires no separate hypothesis on decoding $`P(x)+2P(y)`$.

## Passing to random words

All entropies are in bits. A random vector on a fixed finite alphabet with $`o(m)`$ expected nonzero entries has entropy $`o(m)`$. Indeed, if the mean proportion is $`p`$ and the alphabet has size $`r\ge2`$, subadditivity and concavity give an upper bound of $`m(h_2(p)+p\log_2(r-1))`$, with $`h_2`$ the binary entropy.

A uniform binary word has expected Hamming distance $`o(m)`$ from $`T`$. To see this, generate a uniform word in $`T`$ bit by bit with conditional probabilities $`p_i`$ for a one, using fresh uniform random numbers in $`[0,1]`$. Compare with the uniform binary word given by the same random numbers and threshold $`1/2`$. By the chain rule,

```math
\sum_i \mathbb E(1-h_2(p_i))=m-\log_2|T|=o(m).
```

For each fixed $`\eta>0`$, the summand before expectation is bounded below by a positive constant whenever $`|p_i-1/2|\ge\eta`$. Thus $`\sum_i\mathbb E|p_i-1/2|=o(m)`$, which bounds the expected distance.

For a vector $`u`$ put $`A(u)=\sum_i a_i u_i`$ and $`D(u)=\sum_i b_i u_i`$. For a digit $`s\in\{0,\ldots,6\}`$ write

```math
g(s)\in\{-1,0,1\},\qquad g(s)\equiv s\pmod3,\qquad h(s)=\frac{s-g(s)}3.
```

Apply $`g,h`$ coordinatewise. In particular $`h`$ takes the successive values $`0,0,1,1,1,2,2`$.

Let $`U`$ have independent digits of any fixed strictly positive law $`\mu`$ on $`\{0,\ldots,6\}`$ symmetric about $`3`$. Then

```math
H(D(g(U))\mid A(U))=o(m). \tag{1}
```

Indeed, write each digit as $`X_i+2Y_i+3Z_i`$ with bits, choosing fairly and independently between the two representations of $`3`$. Reflection about $`3`$ complements all three bits. Thus each word $`X,Y,Z`$ is marginally uniform, and $`g(U)=X-Y`$. Replace each word by a nearest member of $`T`$. The three signed edit vectors have total entropy $`o(m)`$ by the distance estimate. Given the edits, $`A(U)`$ and the three error values of the replacements, we know their weighted sum in $`P`$. The list hypothesis now costs only $`o(m)`$ more bits to specify the difference of their parameters. Undoing the edits gives $`D(g(U))`$, proving (1).

## Recovering the individual residues

We claim, for every such law $`\mu`$, that

```math
H(g(U)\mid A(U))=o(m). \tag{2}
```

The difficulty is that two signed digit vectors can have the same $`D`$. We use an auxiliary random step to determine which sign to allow at each position.

Fix $`0<\delta<\frac12\min_s\mu(s)`$. At a digit $`s`$, move to each available neighbour $`s\pm1`$ in the alphabet with probability $`\delta/\mu(s)`$, otherwise stay. Take these steps independently and write $`U'=U+V`$. The probability flow in each direction across each adjacent pair is $`\delta`$, so $`U'`$ has the same law as $`U`$. Write

```math
B=h(U')-h(U)=\frac{V+g(U)-g(U')}3 .
```

Given $`V`$, each $`B_i`$ is either $`0`$ or $`V_i`$. Consequently $`D(B)`$ determines $`B`$ given $`V`$, by the subset sum hypothesis after translating the negative positions by one. Since $`A(U')=A(U)+A(V)`$, applying (1) twice gives

```math
H(B\mid A(U),V)\le H(D(g(U))\mid A(U))+H(D(g(U'))\mid A(U'))=o(m).
\tag{3}
```

Let $`C=(A(U),V,B)`$ and $`C_i=(A(U),V_{-i},B_{-i})`$, where the subscript deletes coordinate $`i`$. The chain rule and conditioning give

```math
\sum_i H(B_i\mid C_i,V_i)\le H(B\mid A(U),V)=o(m).
\tag{4}
```

Given $`C_i`$, let $`p_+,p_-`$ be the conditional probabilities that $`g(U_i)`$ equals $`1,-1`$ respectively. In both cases the step $`V_i=-1`$ is available. Its probability given the digit and $`C_i`$ is at least $`\delta`$, since the random choice for this step is fresh. On that step the positive sign gives $`B_i=0`$ and the negative sign gives $`B_i=-1`$. Thus

```math
H(B_i\mid C_i,V_i)\ \ge\ 2\delta\,\mathbb E\min(p_+,p_-).
```

In fact, for a fixed realization of $`C_i`$ the two masses with $`V_i=-1`$ and $`B_i=0,-1`$ are at least $`\delta p_+,\delta p_-`$, and $`h_2(t)\ge2\min(t,1-t)`$.

Choose $`s_i\in\{-1,1\}`$ from $`C_i`$ to be the more likely sign, breaking ties in favour of $`1`$. For fixed $`\delta`$, (4) shows that in expectation only $`o(m)`$ coordinates of $`g(U)`$ fall outside $`\{0,s_i\}`$. The exceptional positions and their values cost $`o(m)`$ bits. Given $`C`$, these exceptions and $`D(g(U))`$ determine the whole residue vector by the same signed subset sum argument. By (1) and (3),

```math
H(g(U)\mid A(U))\le H(V)+o(m)
 \le m\big(h_2(12\delta)+12\delta\big)+o(m).
```

Here $`\Pr(V_i\ne0)=12\delta`$ from the six adjacent pairs. Take the limit superior after division by $`m`$, then let $`\delta`$ decrease to zero. This proves (2).

## From residues to all seven digits

Now take $`U`$ uniform on $`\{0,\ldots,6\}^m`$. By (2) we can recover $`g(U)`$ from $`A(U)`$ at entropy cost $`o(m)`$. This gives $`A(h(U))=(A(U)-A(g(U)))/3`$.

Let $`R`$ be independent of $`U`$ and uniform on $`\{0,\ldots,4\}^m`$. The digits of $`Q=h(U)+R`$ are independent with a fixed symmetric law of full support on $`\{0,\ldots,6\}`$, since $`h(U_i)`$ has probabilities $`2/7,3/7,2/7`$. From $`A(h(U))`$ and $`R`$ we know $`A(Q)`$. The vector $`g(Q)`$ together with $`R`$ determines $`h(U)`$, since the three possible digits $`0,1,2`$ are distinct modulo three. Therefore a second application of (2) yields

```math
H(h(U)\mid A(h(U)))=H(h(U)\mid A(h(U)),R)
 \le H(g(Q)\mid A(Q))=o(m).
```

Thus $`H(U\mid A(U))=o(m)`$ and $`H(A(U))=m\log_2 7-o(m)`$. The edits and error values from the proof of (1) also recover $`A(U)`$ from the weighted sum of the three replacement words in $`T`$ at cost $`o(m)`$. That sum therefore has entropy at least $`m\log_2 7-o(m)`$. This proves the theorem, since $`W`$ has at most $`6M-5`$ possible values in the interval case.

## Cost of the second block

Give each $`x\in T`$ any additional label $`L(x)`$ in an interval of $`H`$ integers. Suppose equal weighted sums in both labels permit only identical triples or the allowed exchange. The pairs $`(P(x),L(x))`$ are distinct by fixing two slots. Their nonzero ordered differences occur just once, since equal differences for $`(u,v)`$ and $`(u',v')`$ give a collision of $`(u,u,v')`$ with $`(u',u',v)`$, and the exchange would require $`u=v`$.

Put $`K=|T|`$ and $`j=\lfloor\log_2(K/2)\rfloor=m-o(m)`$. There are at most $`K/2`$ prefixes of length $`j`$. Hence at least $`K`$ ordered pairs of distinct words share a prefix, by Cauchy–Schwarz. Their $`P`$ differences have at most $`3^{m-j}|\operatorname{im}e|^2=2^{o(m)}`$ possibilities, and their $`L`$ differences have at most $`2H-1`$. This gives $`H\ge 2^{m-o(m)}`$, using the prefix argument of the [original construction, §3](https://github.com/1337isnot1337/solved-conjectures/tree/c47c093d9c98b6323eee7b8bf31daf03027cf234/research/zhao-weighted-sums/orthogonal).

In this model $`MH\ge14^{m-o(m)}`$. The best possible exponent in the product budget is therefore $`\log 2/\log 14`$. The proof does not constrain joint constructions in which the first block leaves exponentially many possible parameter differences, or general nonlinear first labels.
