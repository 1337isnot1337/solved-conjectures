# More sums below a cutoff by repeating part of a period

For $`N\ge 1`$, let $`f(N)`$ be the maximum of $`|(A+A)\cap[1,N]|`$ over sets of exactly $`\lfloor\sqrt N\rfloor`$ integers in $`[1,N]`$. Repeated summands are allowed.

**Theorem.** For [Erdős problem 819](https://www.erdosproblems.com/819),

```math
\liminf_{N\to\infty}\frac{f(N)}N\ \ge
\frac{234915353489}{490776000000}\ \gt 0.478661.
```

The construction extends [Yu Leon Liu's reflected Sidon construction](https://leon2k2k2k.github.io/assets/pdf/erdos/erdos819.pdf). The key change is to use *more than one period* of a cyclic Sidon set. Repeating a fraction $`t`$ of the points costs only order $`t^2`$ of the pairs. It lets us shorten the period relative to the cutoff, making the two reflected blocks fit better. We count the loss inside each of the three sumsets before averaging their intersections.

## Parameters

Fix
```math
w=\frac{143}{125},\quad q=\frac{347}{500},\quad
c=3w-q,\quad r=c-2w^2,\quad t=w-1.
```

We use $`1\lt w\lt2`$, $`0\lt q\lt1`$, $`0\lt 2r\lt1`$, $`c\gt 2w`$ and $`c+w\lt 4w^2`$. In units of one period, $`w`$ is the length of a block, $`c`$ the reflection parameter, $`q`$ the width of each overlap and $`2r`$ the overflow past the cutoff.

Given a large $`N`$, take the largest prime $`p\le \sqrt N/(2w)`$ and put $`M=p(p-1)`$. The prime number theorem gives
```math
N/M\ \longrightarrow\ 4w^2.
```

## Cyclic set and its extension

Use the [Ruzsa construction, (4.6)](https://bibliotekanauki.pl/articles/1391676.pdf#page=10). For a primitive root $`g`$ modulo $`p`$ take the $`p-1`$ integers $`x_i\in[1,M]`$ defined by
```math
x_i\equiv i\pmod{p-1},\qquad x_i\equiv g^i\pmod p,\qquad 1\le i\le p-1.
```

Their set $`X`$ is Sidon modulo $`M`$. A sum modulo $`M`$ determines the sum and product of the two powers of $`g`$ modulo $`p`$, hence the unordered pair of indices. In particular the ordered nonzero differences are all distinct modulo $`M`$.

The measures placing mass $`M^{-1/2}`$ at each $`x_i/M`$ converge weakly to Lebesgue measure on $`[0,1]`$. Indeed for each fixed nonzero integer $`h`$, eventually the character $`e^{2\pi i h x/M}`$ is nontrivial. The squared modulus of its sum on $`X`$ is the diagonal $`p-1`$ plus the character sum on the nonzero differences. Only
$`M-1-(p-1)(p-2)=2p-3`$ nonzero residues are missing. The complete nonzero character sum is $`-1`$, so the square is $`O(p)`$. Now apply the Fourier criterion for equidistribution, using $`(p-1)/\sqrt M\to1`$.

Take
```math
Y=X\cap[1,tM],\qquad B=X\cup(M+Y),\qquad
b=|B|,\quad j=|Y|.
```

Consequently $`b/\sqrt M\to w`$, $`j/\sqrt M\to t`$, and the measure of the scaled points of $`B`$ with mass $`M^{-1/2}`$ per point tends to Lebesgue measure on $`[0,w]`$.

## Exact count before reflection

Write $`S=B+B`$ and $`D=B-B`$. Then
```math
|S|=\binom{b+1}{2}-\binom j2,\qquad
|D|=b^2-b-2j-j(j-1)+2\,\mathbf{1}_{j>0}+1.
```

For sums, different unordered residue pairs cannot interfere. With distinct residues, exactly one sum is lost if both are doubled, since either summand can be raised by $`M`$. Equal residues with both representatives give three different sums. For differences, each ordered pair of different residues likewise loses one value exactly when both are doubled. Equal residues give $`0`$ and, if $`j>0`$, also $`\pm M`$. There are $`b+2j`$ ordered pairs of equal residues.

In particular
```math
\frac{2|S|+|D|}{M}\ \longrightarrow\ 2w^2-2t^2 .
```

## Reflection and the two losses

Fix a small $`\eta>0`$. Choose $`T`$ uniformly among integers in $`[(c-\eta)M,(c+\eta)M]`$. The set $`A_0=B\cup(T-B)`$ has $`2b`$ elements in $`[1,N]`$ by the strict parameter inequalities. Its sums form
```math
S,\qquad T+D,\qquad 2T-S.
```

The first and third sets are disjoint since $`T>2wM`$. The first two are below the cutoff since $`T+wM\le N`$. Reflection around $`T`$ interchanges the outer sets and preserves the middle one. Hence the exact count up to $`N`$ is
```math
2|S|+|D|-2|S\cap(T+D)|-|\{s\in S:s\lt 2T-N\}|.
```

**Overflow.** The last count is at most the number of unordered pairs of $`B`$ with sum below $`(2r+2\eta+o(1))M`$. After division by $`M`$ its limsup is at most $`(r+\eta)^2`$, by half the area of the corresponding triangle in $`[0,w]^2`$. Diagonal pairs contribute only $`O(b)`$. The area estimate follows from convergence of the product measures, since the limiting boundary has zero area.

**Intersections.** Sum $`|S\cap(T+D)|`$ over the allowed integers $`T`$. Each contribution has the form
```math
T=x_1+x_2-x_3+x_4,\qquad x_i\in B,
```
where $`x_1+x_2`$ is the common sum and $`x_3-x_4`$ is its difference from $`T`$. Counting all such quadruples with the first pair unordered gives an upper bound. Under scaling by $`M`$, put
```math
(u_1,u_2,u_3,u_4)
=(w-x_1/M,w-x_2/M,x_3/M,w-x_4/M).
```
All four coordinates are nonnegative and their sum lies in $`[q-\eta,q+\eta]`$. For $`\eta`$ small we have $`0\lt q-\eta\lt q+\eta\lt w`$. The four-dimensional volume is therefore the difference of two simplex volumes. The scaled counting measure on ordered quadruples with weight $`M^{-2}`$ per tuple tends to Lebesgue measure on this box. Tuples with $`x_1=x_2`$ contribute $`O(b^3)=o(M^2)`$, so we divide by two for the unordered pair. Dividing also by the $`2\eta M+O(1)`$ choices of $`T`$ gives
```math
\limsup_{N\to\infty}\frac{\mathbb E|S\cap(T+D)|}{M}
\le \frac{(q+\eta)^4-(q-\eta)^4}{96\eta}
=\frac{q^3+q\eta^2}{12}.
```
This average uses no independence assumption about sums and differences of the same set.

## Passing to the exact cardinality

At least one allowed $`T`$ attains at least the mean truncated count. Since $`2b=\sqrt N+o(\sqrt N)`$, we may add arbitrary unused elements of $`[1,N]`$ or delete $`o(\sqrt N)`$ elements to reach $`\lfloor\sqrt N\rfloor`$. Each deletion loses at most $`2b`$ sums. Thus for every fixed sufficiently small $`\eta`$,
```math
\liminf_{N\to\infty}\frac{f(N)}N
\ge \frac{2w^2-2t^2-(q^3+q\eta^2)/6-(r+\eta)^2}{4w^2}.
```
Letting $`\eta`$ tend to zero and substituting the rational parameters gives
```math
\frac12-\frac{2(w-1)^2+q^3/6+(3w-2w^2-q)^2}{4w^2}
=\frac{234915353489}{490776000000}.
```

The calculation also permits $`w=1`$. Setting $`q=2(\sqrt2-1)`$ then recovers Liu's $`(16\sqrt2-17)/12`$. The gain comes from the extra part of a period. The construction has a positive proportional loss of sums, so it gives no quasi-Sidon family at this density.
