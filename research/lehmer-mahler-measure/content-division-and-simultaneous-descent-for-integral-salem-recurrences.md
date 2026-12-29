# Content division and simultaneous descent for integral Salem recurrences

Let $`\beta>1`$ be a Salem number of degree $`d`$, with minimal polynomial $`P`$, logarithm $`h=\ln\beta`$, and order $`O=\mathbb Z[\beta]`$. Consider a nonzero integral bilateral recurrence $`f(n)=\mathrm{Tr}(\eta\beta^n)`$ on this orbit. Let $`a,b`$ be the weights at the embeddings sending $`\beta`$ to $`\beta,\beta^{-1}`$, respectively, and put $`M=\sum_{|\sigma\beta|=1}|\sigma\eta|`$, summing both members of each complex pair. We measure the exterior contribution by $`E=\sqrt{|ab|}`$. A filter $`F(S)`$ multiplies the residue by $`F(\beta)`$. After filtering we divide all moments by their positive common content. We call a primitive input minimal here if no such nonzero output strictly lowers both $`E`$ and $`M`$. This allows arbitrary integral filters and signed or complex weights. The earlier [residue-rank bound for a shortest positive interlacer](prime-divisibility-and-the-residue-rank-of-a-shortest-salem-interlacer.md#how-many-residue-coordinates-must-remain-active) uses squares to keep a trace-field residue totally positive.

A finite comparison of the number of words with the size of a residue group gives an explicit filter lowering both scores at once. Its consequences include a positive proportion of independent residue coordinates at primes above the square root of the degree for any minimal input in a putative near-one family. Conversely, for some primitive inputs at every fixed Salem source, degree $`d-2`$ is necessary and sufficient to reach a fixed budget on both scores. These results apply to Salem recurrences. The uniform lower bound on Mahler measure in Lehmer’s conjecture remains open.

## Exact content for each width

The trace dual of the monogenic order is $`O^\vee=P'(\beta)^{-1}O`$. Indeed, Lagrange interpolation gives $`\mathrm{Tr}(\beta^j/P'(\beta))=0`$ for $`0\le j<d-1`$, and one for $`j=d-1`$. Higher such moments are integers by the monic recurrence, so the trace matrix pairing the power basis with its copy divided by $`P'(\beta)`$ is integral and has determinant $`\pm1`$ by its anti-diagonal. Negative powers belong to $`O`$ since $`\beta`$ is a unit. Thus $`\eta=H(\beta)/P'(\beta)`$ for a unique integral numerator of degree less than $`d`$. Its coefficient content equals the moment content. Normalize the input so that $`H`$ is primitive. For $`1\le N\le d`$ let $`B_N`$ have as columns the power-basis remainders of $`H,TH,\ldots,T^{N-1}H`$ modulo $`P`$. For an integer modulus $`q\ge2`$ and Smith factors $`1=b_1\mid\cdots\mid b_N`$, every nonzero filter of degree less than $`N`$ with coefficient vector $`v`$ has

```math
 c(F)=\gcd((B_Nv)_i),\qquad
 D_{q,N}=|\mathrm{im}(B_N\bmod q)|
        =\prod_{i=1}^N\frac{q}{\gcd(q,b_i)}.                 \tag{1}
```

The image counts residue classes of words, and its kernel has size $`\prod_i\gcd(q,b_i)`$ in $`(\mathbb Z/q)^N`$. These formulas include primes dividing the discriminant and the order index. The columns are rationally independent because the field element $`H(\beta)`$ is nonzero. The entries of the first column are primitive, giving $`b_1=1`$. For primitive filters the possible contents are exactly the divisors of $`b_N`$. In Smith coordinates the content divides $`b_N`$ by Bézout on the primitive coordinates. For $`N\ge2`$ the vector with first coordinate $`q`$, last coordinate one and remaining coordinates zero attains every $`q\mid b_N`$. For $`N=1`$ the only content is one. Over $`\mathbb F_\ell`$ the rank and the first possible primitive filter giving content divisible by $`\ell`$ follow from

```math
 r_\ell=\deg\frac{\bar P}{\gcd(\bar P,\bar H)},\qquad
 D_{\ell,N}=\ell^{\min(N,r_\ell)},\qquad
 \ell\mid c(F)\quad\Longleftrightarrow\quad
 \frac{\bar P}{\gcd(\bar P,\bar H)}\mid\bar F.                \tag{2}
```

If $`r_\ell<d`$, the monic lift of the indicated factor realizes the first degree $`r_\ell`$. If $`r_\ell=d`$, no reduced primitive filter does so. At full width $`b_d`$ is the least positive $`s`$ with $`s/H(\beta)\in O`$, since the cokernel is $`O/H(\beta)O`$. The filter representing $`s/H(\beta)`$ is primitive and gives numerator one after division. More generally, for any primitive target numerator $`J`$, express $`J(\beta)/H(\beta)`$ in the rational power basis and clear denominators. Full content division recovers $`J`$. Thus full-width minimization is over the entire primitive trace dual, independently of the starting residue. At $`H=1`$ every reduced primitive filter has content one, however large the ramification. Minimal inputs exist at every fixed source. Among residues with $`E,M`$ bounded, a power of $`\beta`$ balances the two real absolute values within a factor $`e^h`$ of each other, preserving both scores and primitivity. The resulting residues lie in a bounded part of the trace-dual lattice, giving only finitely many pairs of scores under the bounds.

## A finite test that lowers both scores

Give the compact embeddings the probability weights $`|\sigma\eta|/M`$. For a coefficient word $`X`$, let $`Z(X)`$ be the vector of its polynomial values at these embeddings, in weighted complex Euclidean norm. For any nonzero difference $`F`$ of two words of width $`N\le d`$ in the same residue class of (1), $`q\mid c(F)`$ and

```math
 \frac{E'}{E}=\frac{\sqrt{|F(\beta)F(\beta^{-1})|}}{c(F)},
 \qquad
 \frac{M'}{M}\le\frac{\|Z(F)\|}{c(F)}.                       \tag{3}
```

Such a difference is nonzero in the number field since it has degree less than $`d`$. Allowing a nonprimitive difference does not affect the resulting primitive output. Let $`X`$ be uniform on a finite word set $`\mathcal W`$. Partition its two real evaluations into $`B`$ boxes so that for two words in the same box the geometric mean of the absolute real differences is strictly less than $`u`$. The following test is constructive by enumerating the words:

```math
 B D_{q,N}\lt |\mathcal W|\left(1-\frac{2\,\mathrm{Var}\,Z(X)}{u^2}\right)
 \quad\Longrightarrow\quad
 \max\{E'/E,M'/M\}\lt u/{q}                                       \tag{4}
```

for some nonzero difference. To prove it, given the box and residue of $`X`$, draw $`Y`$ independently and uniformly from that same cell. Then $`\Pr(X=Y)`$ is the number of nonempty cells divided by $`|\mathcal W|`$. Moreover $`\mathbb E\|Z(X)-Z(Y)\|^2=2\mathbb E\,\mathrm{Var}(Z(X)\mid\mathrm{cell})\le2\mathrm{Var}\,Z(X)`$. If every distinct pair in a cell had distance at least $`u`$, these facts would contradict the strict hypothesis of (4). Taking $`u=q`$ gives a strict simultaneous descent. Hence a minimal input satisfies $`B D_{q,N}\ge|\mathcal W|(1-2\mathrm{Var}\,Z/u^2)`$ when $`u=q`$.

For $`s`$-subsets of $`N`$ places, $`1\le s<N`$, each single-place compact vector has norm one. Sampling without replacement gives $`\mathrm{Var}\,Z\le s(N-s)/(N-1)`$: the exact variance multiplies this factor by the average squared distance of the single-place vectors from their mean. Put $`t=(N-1)h`$. Half-open intervals of width $`u`$ on both real axes give

```math
 B\le (1+s e^t/u)(1+s/u),\qquad |\mathcal W|=\binom Ns.       \tag{5}
```

One may take $`B=1`$ whenever $`2s\sinh(t/2)<u`$. Both sums use exactly $`s`$ terms, so their differences are at most $`s(e^t-1)`$ and $`s(1-e^{-t})`$ on the two real axes. Thus $`u=2\sqrt s`$ and $`\binom Ns>2BD_{q,N}`$ suffice for a contraction by a factor less than $`2\sqrt s/q`$. The exponential in (5) costs only $`t`$ in the logarithm, at any width. For all words with coefficients $`0,\ldots,L`$, $`L\ge1`$, independence gives

```math
 |\mathcal W|=(L+1)^N,\qquad \mathrm{Var}\,Z=NL(L+2)/12,
 \qquad B\le(1+NL e^t/u)(1+NL/u).                            \tag{6}
```

Here $`u=L\sqrt N`$ makes $`1-2\mathrm{Var}\,Z/u^2\ge1/2`$. Thus $`(L+1)^N>2BD_{q,N}`$ yields a contraction by a factor less than $`L\sqrt N/q`$.

These tests constrain minimal inputs across degrees. In any sequence with $`h\to0`$, $`d\to\infty`$. For each fixed prime $`\ell`$ and fixed positive integer $`s<\ell^2/2`$, take $`N=\min(d,\lfloor c_{\ell,s}/h\rfloor)`$ with a fixed sufficiently small positive constant so that the one-box clause in (5) holds at $`u=\ell`$. Then $`r_\ell\ge s\log_\ell N-O_{\ell,s}(1)`$. In fact $`N\asymp_{\ell,s}1/h`$ for large degree by [Dobrowolski's lower bound](https://doi.org/10.4064/aa-34-4-391-401). At every prime between fixed positive multiples of $`\sqrt d`$, (4)–(5) give $`r_\ell\gg d/\ln d`$ by taking $`N=d`$, $`s=\lfloor\min(d/2,\ell^2/4)\rfloor`$ and $`u=\ell`$. The loss in $`\ln B`$ is $`o(d)`$. For each fixed $`\varepsilon>0`$ and every prime $`\ell\ge d^{1/2+\varepsilon}`$, use (6) with $`N=d`$, $`L=\lfloor\ell/(2\sqrt d)\rfloor`$ and $`u=\ell`$. This gives uniformly

```math
 \frac{r_\ell}{d}\ge 1-\frac{\tfrac12\ln d+h+O(1)}{\ln\ell}
 \ge \frac{2\varepsilon}{1+2\varepsilon}-o(1).               \tag{7}
```

For small moduli there is also a direct order test. Let $`k`$ be the period of $`H`$ under multiplication by $`\beta`$ modulo $`qO`$, so $`k\le D_{q,d}-1`$ since $`H`$ is primitive. The filter $`T^k-1`$ has $`q\mid c(F)`$, compact values of absolute value strictly below two by nontorsion, and exterior geometric mean $`2\sinh(kh/2)`$. At a minimal input $`kh\ge2\,\mathrm{arsinh}(q/2)`$, including $`q=2`$. The Smith tests and (4) apply to each observed input. They supply no upper bound on its local ranks that would guarantee descent at every source.

## A sharp obstruction for short filters at each fixed source

For every fixed $`\beta`$ there are primitive, integral inputs supported on its full conjugate orbit, with positive neutral variation at most two, which require degree exactly $`d-2`$ to keep both the post-division exterior product and the post-division compact variation bounded. More explicitly, for every fixed budget $`B`$, all filters of degree at most $`d-3`$ fail for all sufficiently late inputs. A degree-at-most-$`d-2`$ filter sends each input to the same fixed primitive sequence whose compact variation is at most $`d-2`$ and whose absolute exterior product is at most one. The example permits the initial exterior weights and the zeroth moment to grow.

Write $`d=2s`$, $`t=\beta+\beta^{-1}`$ and $`R=\mathbb Z[t]`$. Choose a totally positive unit $`v`$ of $`R`$ whose distinguished real embedding exceeds one and all its other embeddings are below one. The squares of units of the maximal order have a full logarithmic lattice in the trace-zero hyperplane, so the specified open cone contains such a lattice vector. A suitable positive power is a unit of $`R`$, by reducing modulo a positive integer multiple of the maximal order that is contained in $`R`$.

Put $`W_m=2\sum_{\sigma\ne\mathrm{id}}\sigma(v)^m`$, summing over the nondistinguished trace embeddings, and let $`D_m=\lfloor1/W_m\rfloor`$. Thus $`W_m\to0`$ and $`D_m\to\infty`$. Use the residue $`\eta_m=v^m(D_m+t)`$ and divide its trace sequence by its input content to get a primitive sequence. Before division its neutral variation is at most $`(D_m+2)W_m\le2`$ for large $`m`$, and $`|\mathrm{Norm}(\eta_m)|\ge (D_m-2)^d`$. All conjugates of $`D_m+t`$ are positive once $`D_m>2`$. After filtering and full output division the initial normalization cancels exactly.

Let $`\Delta=|\mathrm{disc}(1,\beta,\ldots,\beta^{d-1})|`$ in the power basis of the Salem order. The integer trace content of a nonzero $`\gamma\in O`$ divides $`\Delta`$ times its coordinate content. In fact the vector of its first $`d`$ trace moments is the trace Gram matrix times its coordinate vector; apply its adjugate. The first $`d`$ moments generate the full moment ideal because all positive and negative powers are in $`O`$. For a primitive filter $`F`$ of degree at most $`d-3`$, multiply $`\eta_m F(\beta)`$ by the order unit $`\beta v^{-m}`$. The result has the power-basis representative $`(T^2+D_mT+1)F(T)`$, of degree less than $`d`$. This polynomial is primitive by Gauss’s lemma. The coordinate content of $`\eta_m F(\beta)`$ is therefore exactly one, including at every ramified prime. Thus the full trace content $`q`$ divides $`\Delta`$ uniformly in $`m,F`$.

All normalized residues are the conjugates of $`\eta_m F(\beta)/q`$. The integer $`|\mathrm{Norm}(F(\beta))|`$ is nonzero. If $`M_F`$ is the outgoing compact variation and $`a_F,b_F`$ the two outgoing exterior weights, arithmetic-geometric mean gives
```math
 |a_Fb_F|\left(\frac{M_F}{d-2}\right)^{d-2}
 \ \ge\ \left(\frac{D_m-2}{\Delta}\right)^d.
```
This diverges even after full content division, irrespective of the heights of the chosen filters.

Conversely, for any nonzero trace-field residue $`\eta`$ and any prescribed nonzero trace-field target $`\tau`$, express $`\tau/\eta`$ as a rational polynomial in $`t`$ of degree at most $`s-1`$. Clear its denominators to obtain $`H\in\mathbb Z[T]`$. Then $`T^{s-1}H(T+T^{-1})`$ is an ordinary integer filter of degree at most $`2s-2=d-2`$. Its trace output before division is a positive integer multiple of the target translated by $`s-1`$, if the target trace sequence was integral. Taking $`\tau=1`$ gives the fixed primitive translate of the ordinary trace asserted above. The same lower bound holds for filters supported in any translate of the indicated interval, since multiplication by a power of $`T`$ preserves both scores and the content. The lower obstruction and this construction determine the exact first admissible filter degree for every sufficiently late input at any fixed budget $`B\ge d-2`$.

No uniform bound on the coefficients of the degree-$`d-2`$ inverse filter is asserted. The obstruction concerns changing this input by a short, primitively divided filter. Other presentations on the same Salem orbit may already have bounded exterior weights.
