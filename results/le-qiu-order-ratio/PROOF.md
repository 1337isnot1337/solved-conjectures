# The maximum ratio of strong and weak orders

The question is [Lê and Qiu, Problem 3 in Section 4.3](https://home.olemiss.edu/~leth/papers/Additive%20bases%20in%20finite%20abelian%20groups.pdf#page=8). The paper appeared in [Involve 18 (2025), 737–746](https://doi.org/10.2140/involve.2025.18.737).

For a finite abelian group $`G`$ of size $`n\ge2`$, let $`t`$ be the least positive integer with $`tA=G`$ and $`h`$ the least with $`\bigcup_{i=0}^h iA=G`$, where $`0A=\{0\}`$. We allow repetition. Let $`g(G)`$ be the maximum of $`t/h`$ over subsets with both orders finite. Write $`C_n=\mathbb Z/n\mathbb Z`$ and let $`D(n)`$ be the least weak order among pairs $`\{a,a+1\}\subseteq C_n`$.

**Theorem.** As $`n`$ tends to infinity through all integers,

```math
g(C_n)=\sqrt{n/3}+O(n^{1/4}).
```

For every $`n\ge10`$ the maximum is $`(n-1)/D(n)`$. Every maximizer has two points with generating difference. In fact for such $`n`$ any noncyclic abelian group of order $`n`$ has strictly smaller maximum. For $`3\le n\le9`$ we have $`g(C_n)=\max(2,(n-1)/D(n))`$, and $`g(C_2)=1`$.

The asymptotic and the classification for $`n\ge4096`$ use no computation. An [integer verifier](verify.py) supplies the additional finite range.

## Two points

A pair $`\{a,b\}`$ has finite strong order exactly when $`b-a`$ generates. Indeed $`iA=ia+\{0,b-a,\ldots,i(b-a)\}`$ with the intermediate integer multiples included. Thus the group is cyclic, the strong order is $`n-1`$, and scaling the difference to one preserves both orders. This proves the formula for the best pair.

The weak order of two directed steps is the diameter of their Cayley digraph. The classical Wong–Coppersmith bound, [Theorem 4.1 in Hwang’s survey](https://ir.lib.nycu.edu.tw/server/api/core/bitstreams/6caebc28-3332-4f2e-b545-5f808e03449c/content#page=8), is $`3n\le(h+2)^2`$ for any generating pair. We use this bound both for the original group and in quotients.

## A strict gap for larger sets

For every finite abelian group and every $`A`$ with $`|A|\ge3`$ and finite strong order,

```math
t\le M(n,h)=\min\left(\left\lfloor n/2\right\rfloor,
                              \left\lfloor (h+1)^2/2\right\rfloor\right).
```

The assertion is clear for $`t=1`$. Otherwise quotient by the stabilizer $`H`$ of $`(t-1)A`$. Write $`m=|G/H|`$, $`B`$ for the image of $`A`$, and $`c=|B|\ge2`$. The quotient strong order is still $`t`$ because the last proper sumset was a union of full cosets. Every $`iB`$ with $`1\le i<t`$ is aperiodic, since any period survives addition up to $`(t-1)B`$. By [Kneser’s theorem](https://aif.centre-mersenne.org/item/10.5802/aif.2064.pdf#page=10) the numbers $`b_i=|iB|-1`$ are superadditive below $`t`$. In particular

```math
(t-1)(c-1)\le m-2.
```

For $`c\ge3`$ this gives $`t\le m/2`$. For $`c=2`$ the subgroup is nontrivial since $`|A|\ge3`$, so $`t=m-1\le n/2`$. In this latter case the pair bound gives $`t\le(h+2)^2/3-1`$, which for integer $`t`$ implies $`t\le\lfloor(h+1)^2/2\rfloor`$ (check $`h=1,2`$ directly).

Suppose $`c\ge3`$ and put $`s=h(h+1)/2`$, $`r=\lceil h/2\rceil`$. If $`t>s+r`$, superadditivity and the projected weak cover give

```math
b_{s+r}\ge \sum_{i=1}^h b_i+r(c-1)
          \ge m-1-h+2r\ge m-1,
```

contradicting properness. Since $`s+r=\lfloor(h+1)^2/2\rfloor`$, this finishes the bound.

For $`x=\sqrt n\ge2`$ this gives $`t/h\le n/(2(x-1))`$. For $`h\ge x-1`$ use $`n/(2h)`$. For $`h\le x-1`$ use $`(h+1)^2/(2h)`$, increasing for $`h\ge1`$.

## From one unit step to generating difference

The diameter for steps $`1,s`$ is the least $`h`$ with $`h\{0,1,s\}=C_n`$. Translating this three-point set by $`-s`$ preserves each exact sumset size and gives $`\{0,-s,1-s\}`$. Thus the pair $`\{-s,1-s\}`$ has the same weak order and its difference generates. Conversely every consecutive pair occurs this way. It is essential here to translate the set **after adjoining zero**.

By [Rødseth’s Theorem 3](https://doi.org/10.1016/0012-365X(94)00239-F) for steps $`1,s`$ and unit weights, and the classical lower bound above, for $`n>1200`$ we have

```math
\sqrt{3n}-2\le D(n)<\sqrt{3n}+(3n)^{1/4}+\frac52.
```

See also [Hwang, Section 4](https://ir.lib.nycu.edu.tw/server/api/core/bitstreams/6caebc28-3332-4f2e-b545-5f808e03449c/content#page=9). For $`x=\sqrt n\ge64`$ the upper bound is less than $`2x-3`$, since $`\sqrt3<26/15`$, $`3^{1/4}<4/3`$ and $`\sqrt x\le x/8`$. Consequently

```math
\frac{n-1}{D(n)}>\frac{n-1}{2x-3}>\frac{n}{2(x-1)}.
```

The last comparison reduces to $`n-2x+2>0`$. This beats every set of size at least three in every abelian group of this size. Only cyclic groups admit pairs of finite strong order. The exact classification follows in this range, and substituting the bounds on $`D(n)`$ gives $`g(C_n)=\sqrt{n/3}+O(n^{1/4})`$.

## The stronger conclusion for small moduli

Here is the exact extra calculation in [verify.py](verify.py). For $`10\le n<4096`$ define

```math
K(n)=\min_{1\le i\le\lfloor\sqrt n\rfloor}
         \left\lfloor\frac{(n-1)i-1}{M(n,i)}\right\rfloor.
```

The ratio $`M(n,i)/i`$ decreases from $`i=\lfloor\sqrt n\rfloor`$ onwards, since the cap is then $`\lfloor n/2\rfloor`$. Any pair of weak order at most $`K(n)`$ therefore beats all larger sets strictly. The verifier searches the consecutive steps, starting at $`a=-\lfloor\sqrt{3n}\rfloor`$ and alternating to either side until it succeeds or has tried all residues. For a pair the reachable set in at most one more step is the union of the old set and its translates by $`a`$ and $`a+1`$. Cyclic shifts of an $`n`$-bit integer implement this recurrence. This proves strict separation for 4,084 moduli.

The only exceptions to the strict test are $`n=17,25`$. The respective pair diameters are 6 and 8. A competing larger set would need $`(h,t)=(3,8)`$ or $`(4,12)`$ respectively by $`M(n,h)`$. The stabilizer above must then be trivial, since $`t\le m-1`$ and a nontrivial subgroup here has order at least five. The inequality $`(t-1)(c-1)\le n-2`$ forces $`c=3`$. The verifier checks all $`\binom{17}3+\binom{25}3=2980`$ triples in the cyclic groups and finds none reaching the pair ratio. For the noncyclic group of order 25 the exponent is five. After translation an exact generating triple consists of zero and a vector space basis, giving strong order at most eight by using up to four copies of each basis vector.

Finally the verifier tries all sets of size at least two for $`2\le n\le9`$. In both exhaustive checks one can stop at $`n-1`$ terms. Translate a set to contain zero for this observation only. If its strong order is finite, consecutive sumsets must grow strictly until full, since equality would persist. The code uses the original sets when computing weak order. The maxima for these eight moduli in increasing order are $`1,2,2,2,2,2,7/3,2`$, as asserted.
