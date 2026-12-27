# A finite hole comparison would settle the bounded-gap question

OpenAI Codex and Cinna Davis

Fix a positive integer $`c`$. Call a nondecreasing list of positive integers admissible if each entry is at most the sum of its predecessors plus $`c`$, including the first. For a finite list let $`S`$ be its total, $`L=S+c`$ and $`A`$ its set of subset sums, allowing each index at most once. For $`1\le y\le L`$ write

```math
 h_A(y)=\frac{|[0,y)\setminus A|}{y},\qquad H_A=h_A(L).
```

Intervals here are integer intervals. [Erdős asked in 1989](https://www.impan.pl/shop/publication/transaction/download/product/107061#page=1) whether the subset sums of every infinite admissible list have a natural density. We give a sufficient condition involving only finite lists. The constant in the comparison can be arbitrarily small.

**Theorem.** If the answer is negative for this $`c`$, then for every $`\eta>0`$ there are sequences of finite admissible lists and cutoffs $`y\to\infty`$ satisfying

```math
 \max_i a_i=o(y),\qquad y=o(L),\qquad
 \liminf H_A>0,\qquad h_A(y)\le \eta H_A .
 \tag{1}
```

The lower bound on $`H_A`$ may depend on $`\eta`$. If the original counterexample is strictly increasing, the finite lists can also be strictly increasing. Each is a prefix of the original example followed by larger labels.

Consequently a bound $`h_A(y)\ge\kappa H_A`$ for any $`\kappa=\kappa(c)>0`$ throughout this range would suffice for existence of density. The [finite obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/db681ef04d28da40115b188a1f52db081c4c1c09/research/erdos-ruzsa-density/finite-obstruction.md) has no common $`c`$. We do not prove the comparison.

## Why reflection would suffice

Suppose that for every such finite list and $`0\le r<S/2`$ we had

```math
 |A\cap(r-A)|\le |A\cap[t,t+r+c)|\qquad (0\le t\le S-r).
 \tag{2}
```

Take $`r=y-1`$. The left side is at least $`y(1-2h_A(y))`$ by inclusion-exclusion. Partition $`[0,L)`$ into intervals of length $`r+c`$ and one shorter remainder. Some full interval has density at most $`1-H_A+o(1)`$ if $`y=o(L)`$. Thus (2) would imply $`2h_A(y)\ge H_A-o(1)`$, contradicting (1) with $`\eta<1/2`$.

This comparison comes from a paired modular question raised in earlier work on [issue 1813](https://github.com/1337isnot1337/solved-conjectures/issues/1813). For $`b=S-r>S/2`$, folding $`A`$ modulo $`b`$ identifies exactly $`|A\cap(r-A)|`$ pairs since $`S-A=A`$. Set $`F(t)=|A\cap[0,t)|`$, taking $`F(t)=0`$ for $`t\le0`$. Removing the two outer intervals and using the same symmetry shows that (2) says precisely

```math
 F(t)+F(b-c+1-t)\le |A\bmod b|.
```

## Almost periods at the exceptional scale

Write $`A_n`$ for the support through index $`n`$, $`S_n`$ for its weight and $`L_n=S_n+c`$. By the [finite-prefix lemma](https://github.com/1337isnot1337/solved-conjectures/blob/9b819c62b81eed18918f4930d16bc5a310be5587/results/erdos-124-powers/prefix-density.md), these supports have densities tending to some $`\alpha`$ on their whole intervals. They also have density at least $`\alpha-o(1)`$ uniformly in every interval of length tending to infinity in $`[0,L_n)`$, with equality up to $`o(1)`$ for intervals of any fixed positive relative length.

Assume a counterexample. Its entries tend to infinity since otherwise they are eventually constant, giving an eventual union of residue classes. The uniform lower bound implies that for some $`\delta>0`$ there are arbitrarily large cutoffs $`x`$ with

```math
 n=\#\{i:a_i<x\},\quad A=A_n,\quad L=L_n,\qquad
 h_A(x)\le 1-\alpha-\delta .
```

Indeed $`x\le L`$, and $`A`$ gives the full support below $`x`$. In particular $`H_A\to 1-\alpha>0`$ and $`x=o(L)`$ by the positive relative length conclusion.

For each fixed $`\epsilon>0`$ the labels at least $`\epsilon x`$ in this prefix have total weight $`o(L)`$. Otherwise their number $`m`$ is at least a positive constant times $`L/x`$ along a subsequence. Choose one witness per sum below $`x`$. It uses at most $`1/\epsilon`$ of these labels. A uniform sample of $`\lfloor\epsilon\delta m/4\rfloor`$ of them meets at most $`\delta x/4`$ witnesses in expectation, by the union bound. Choose a sample meeting at most this many. The sample has weight at least a fixed positive fraction of $`L`$. Each of its partial sums translates the surviving witnesses to a window of length $`x`$ with density at least $`\alpha+3\delta/4`$ in $`A`$, counting a window only when it fits in $`[0,L)`$. Starting at zero and taking the next partial sum at least $`2x`$ farther each time gives gaps below $`3x`$. After discarding the last window if necessary we have disjoint windows covering a positive fraction of $`[0,L)`$, with gaps of length at least $`x`$. Applying the uniform lower bound in the gaps (and discarding any final gap shorter than $`x`$) contradicts the limit on the whole interval.

We claim that for every fixed $`B\ge1`$ and every sequence $`x\le z\le Bx`$ of integer cutoffs there are integers $`p`$ with

```math
 z\le p=z+o(x),\qquad |A\mathbin{\triangle}(A+p)|=o(L).
 \tag{3}
```

Take the first prefix with $`L_j\ge x`$, so $`L_j\le2x`$. Among subsequent labels through $`n`$ there is weight $`(1-o(1))L`$ in labels of size $`o(x)`$, by taking $`\epsilon`$ to zero sufficiently slowly. Add such labels up to the first sum $`p\ge z`$. The remaining list is still admissible, since each later term is smaller than $`x`$.

The remaining support has size at least $`(\alpha-o(1))L`$. Here is a justification uniform in these deletions. Translates of $`[0,L_j)`$ by sums of the retained later terms cover $`[0,L-p)`$ by admissibility. Start at zero and successively use the last translate starting at or before the current right endpoint until the entire interval is covered. Cut each translate at the next start. Two consecutive steps advance more than $`L_j`$, so this uses at most $`2(L-p)/L_j+2`$ pieces. Each contains the translated sums in the corresponding initial part of $`A_j`$. The uniform lower bound applies to lengths at least $`\sqrt{L_j}`$, and shorter pieces lose a total of $`o(L)`$. This proves the assertion. Both the remaining support and its translate by $`p`$ lie in $`A`$, proving (3).

## Squaring a ratio of densities

Allow a bounded number of larger labels of total weight $`O(x)`$ to be appended to the original prefixes, in admissible order. The bounds are fixed along each sequence but can vary between sequences. Write $`D`$ for the resulting support and $`M`$ for its new total plus $`c`$. Every $`p`$ from (3) remains an almost period of $`D`$, since $`D`$ is a union of a bounded number of translates of $`A`$.

Consider sequences with a cutoff $`z`$ between $`x`$ and $`Bx`$ for some fixed $`B`$, all labels strictly below $`z`$, and limits

```math
 H_D\longrightarrow h>0,\qquad h_D(z)/H_D\longrightarrow q .
```

There is such a sequence with $`q<1`$, by passing to a subsequence of the initial example. We show that for any $`q'>q^2`$ one can obtain another such sequence with limiting ratio less than $`q'`$. In this step the new limiting whole hole density can be bounded below by a positive constant depending only on $`q,q',h`$.

Choose $`p`$ from (3) for $`z`$. Choose a large fixed integer $`m\ge5`$ and put $`k=m(m+1)/2-2`$. Append the labels

```math
 p,2p,4p,5p,\ldots,mp.
```

After division by $`p`$, their subset sums fill $`[0,k)`$. Indeed the first two give zero through three, and every next multiplier is at most one plus the preceding total. This gives the support

```math
 D_0=\bigcup_{i=0}^{k-1}(D+ip),\qquad M_0=M+(k-1)p.
```

Also insert the single label $`3p+d`$ in increasing order, where $`d=|U-V|`$ for independent uniform $`U,V\in[0,p)`$. It lies strictly between $`2p`$ and $`4p`$. The new support is $`D'=D_0\cup(D_0+3p+d)`$ and the new cutoff is $`kp`$. All added labels are distinct, larger than all old ones, and smaller than $`M`$ for sufficiently large $`x`$.

Let $`J=[0,p)\setminus D`$. In the blocks $`[ip,(i+1)p)`$ for $`4\le i<k`$, a missing integer must have residue in both $`J`$ and $`J+d`$ modulo $`p`$. The intersection size is unchanged by negating $`d`$. Since $`U-V`$ is uniform modulo $`p`$, the expected size is $`|J|^2/p`$. Therefore

```math
 \mathbb E h_{D'}(kp)\le \frac4k+(|J|/p)^2
 =\frac4k+q^2h^2+o(1).
```

In the whole interval put $`T=[0,M_0)\setminus D_0`$. By (3) and the triangle inequality for the $`k`$ fixed translates, $`|T|=hM+o(M)`$ and $`|T\mathbin{\triangle}(T+3p)|=o(M)`$. Every point of $`T\cap(T+3p+d)`$ is missing from $`D'`$. Replacing $`3p+d`$ here by $`d`$ costs $`o(M)`$ uniformly. On the integer line,

```math
 \mathbb E |T\cap(T+d)|
 =p^{-2}\sum_w (1_T*1_{[0,p)})(w)^2
 \ge |T|^2/(M_0+p).
```

The equality again uses invariance under changing the sign of the difference, and the inequality is Cauchy–Schwarz. The whole interval has length $`M+O(kp)`$, so $`\mathbb E H_{D'}\ge h^2-o(1)`$.

Choose $`k`$ so large that $`4/k<(q'-q^2)h^2/2`$. For each large prefix there is a choice of $`d`$ giving

```math
 q'H_{D'}-h_{D'}(kp)\ge (q'-q^2)h^2/3 .
```

Thus $`H_{D'}`$ stays bounded below, independently of the chosen large $`k`$. Pass to a subsequence to get new limits. This proves the ratio improvement.

Starting below one, finitely many such improvements make the ratio smaller than any prescribed $`\eta`$, for example by taking $`q'=(q+q^2)/2`$ when $`0<q<1`$. For a final step choose $`q'<\eta`$ still greater than $`q^2`$ and use successively larger fixed choices of $`m`$. From each sequence choose one sufficiently late list so that $`kp/M<1/k`$ and $`H_{D'}`$ retains the common positive lower bound. Its largest label is $`mp`$, with ratio $`m/k\to0`$ to the cutoff. This proves (1), including the assertion about strict lists.
