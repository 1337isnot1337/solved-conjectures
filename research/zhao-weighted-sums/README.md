# Zhao’s weighted three-sum question

**Open.** [Zhao’s question in the comments on Green 16, p. 11](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=11) asks for exponent $`1/3`$. [Yekhanin’s four moment checks](audit.md#prior-bound-from-coding-theory) already give $`1/4-o(1)`$. A [three-check reduction](frobenius.md) identifies the remaining obstruction for a different choice of checks.

The ternary example below is retained as an earlier attempt only. Its exponent $`\log 3/(2\log 13)=0.21415867\ldots`$ is weaker than the prior bound. Neither the example nor the prior bound is a discovery claim.

[Sources, scope and checks](audit.md) · [Verification script](check.py) · [Research issue 1715](https://github.com/1337isnot1337/solved-conjectures/issues/1715)

Let $`g(N)`$ be the largest size of a subset of $`[N]=\{1,\ldots,N\}`$ in which every solution of

```math
 x+2y+3z=x'+2y'+3z'
```

is trivial. This means that, at every value, the total weight assigned to that value is the same on both sides. The only different subsets of the weights with the same sum are $`\{1,2\}`$ and $`\{3\}`$. Thus the two triples must coincide, or they must have the forms $`(u,u,v)`$ and $`(v,v,u)`$. In particular $`m`$ elements give exactly $`m^3-\binom m2`$ different sums if the condition holds. There are at most $`6N-5`$ possible sums. Zhao asks if the counting exponent is attained up to a vanishing loss.

## Construction

**Theorem.** For every integer $`d\ge1`$ there is a set of size $`3^d`$ in $`[13^{2d}]`$ with the required property. Consequently

```math
g(N)\ge \tfrac13 N^{\log 3/(2\log 13)} .
```

**Proof.** Fix a basis of $`K=\mathbb F_{3^d}`$ over $`\mathbb F_3`$. Write the two coordinates of

```math
 P(t)=(t,t^2)\in K^2
```

in that basis. Use the resulting $`2d`$ entries, represented by $`0,1,2`$, as the digits of an integer $`E(t)`$ in base 13. Take all the $`E(t)+1`$. These are distinct and in the indicated interval. Translation does not affect the equation.

Write a collision using field parameters $`s,t,u`$ on one side and $`s',t',u'`$ on the other. Each digit in the weighted sum before translation lies between zero and $`2(1+2+3)=12`$. Hence the digit sums agree separately. Reducing each modulo three recovers

```math
 P(s)-P(t)=P(s')-P(t').
```

If $`s\ne t`$, the first coordinate gives the nonzero difference and the ratio of the second coordinate to the first gives the sum. As two is invertible this recovers the ordered pair $`(s,t)`$. Cancel its two **integer** contributions to recover $`u=u'`$.

If $`s=t`$, then $`s'=t'`$. In the integers cancel the common factor three, obtaining

```math
 E(s)+E(u)=E(s')+E(u').
```

The digit sums again agree without carries. Reduction modulo three gives the sum and the sum of squares of the two field parameters. This determines their product by squaring the sum and subtracting the sum of squares, then dividing by two. The unordered pairs agree, including multiplicities. The possible exchange is precisely the other trivial solution.

Take $`d=\lfloor\log N/(2\log13)\rfloor`$ for the lower bound, using a singleton if $`d=0`$. This proves the theorem.

The argument works for positive weights $`a,b,c=a+b`$ and any odd prime $`p`$ dividing $`c`$ but not $`a`$. Use $`\mathbb F_{p^d}`$ and radix $`B=2c(p-1)+1`$. The reduction gives $`a(P(s)-P(t))`$, and the equal-parameter case cancels $`c`$ over the integers. The construction yields $`p^d`$ elements of $`[B^{2d}]`$.

## The difference-set criterion

A finite set $`A`$ of integers has Zhao’s property if and only if both of the following hold.

1. Every nonzero difference of two elements of $`A`$ has just one ordered representation.
2. In $`D=A-A`$, including zero, $`d_1+2d_2=3d_3`$ implies $`d_1=d_2=d_3`$.

Indeed, use $`d_1=x-x'`$, $`d_2=y-y'`$ and $`d_3=z'-z`$. Every triple in $`D`$ can be represented this way. Triviality forces all three differences equal, and using two different representations of one nonzero difference would violate triviality. Conversely, common difference zero forces identical triples. A nonzero common difference with a unique representation forces the exchange.

## Why changing place values alone has a limit

Suppose $`E(v)=\sum_{i=1}^m k_i v_i`$ for integer weights $`k_i`$ on the entire cube $`\{0,1,2\}^m`$. Suppose equality of the two weighted three-sums always implies equality of the first two words’ difference vectors modulo three. Then

```math
 \max E-\min E\ \ge\ (13^m-1)/6.
```

Every integer from zero to twelve occurs as $`x+2y+3z`$ for digits in $`\{0,1,2\}`$, since $`x+2y`$ fills zero through six. Thus any relation $`\sum_i k_i h_i=0`$ with $`|h_i|\le12`$ can be realized as a difference of two such weighted sums, independently in each coordinate. The hypothesis gives $`3\mid h_i`$ for all $`i`$. Divide the relation by three and repeat. All $`h_i`$ must vanish. The $`13^m`$ sums with digits zero through twelve are therefore distinct, in an interval of length $`12\sum_i |k_i|=6(\max E-\min E)`$. Base 13 attains equality.

This restriction uses the whole cube. A construction exploiting relations on the parabola alone, or another encoding, could evade it.
