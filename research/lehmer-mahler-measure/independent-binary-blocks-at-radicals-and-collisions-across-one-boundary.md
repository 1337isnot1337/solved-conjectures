# Independent binary blocks at radicals and collisions across one boundary

Split the nonnegative exponents into intervals $`I_j=[a_j,a_j+j)`$, where $`a_j=j(j-1)/2`$. A set of positions is *dissociated* at $`x`$ if all finite binary subset sums on those powers of $`x`$ are distinct. A single dissociated set meeting every $`I_j`$ in at least $`\delta j`$ positions gives independently usable block alphabets of sizes at least $`2^{\delta j}`$, starting with the first block.

For a fixed nontorsion algebraic unit $`u`$, let $`D(u)`$ be the limiting maximum density of dissociated positions in a long interval. Along roots $`\alpha^b=u`$ satisfying $`[\mathbb Q(\alpha):\mathbb Q(u)]=b`$,

```math
 \lim_{b\to\infty}\ \sup_{S\ \mathrm{dissociated\ at}\ \alpha}
       \ \inf_{j\ge1}\frac{|S\cap I_j|}{j}=D(u).                         \tag{1}
```

For any hypothetical sequence of Salem numbers $`\lambda`$ with $`H=\log\lambda\to0`$, one can take $`u=\lambda`$ and guarantee a rate $`(1-O(H))H`$ in every block, uniformly over **all** radical degrees $`b`$ satisfying the degree hypothesis. One selection works at every stopping index. The final section shows why choosing a uniform subset of each ordinary block support cannot in general yield even two independent neighboring alphabets beyond half the native growth rate. [Prescribed binary blocks at a fixed unit](independent-alphabets-in-consecutive-binary-blocks.md) · [Global dissociation density under power substitution](periodic-dissociated-powers-and-the-mahler-gap.md#powers-and-even-substitutions)

## Distributing a periodic selection across the blocks

Group exponents $`ib+s`$ by $`0\le s<b`$. Since $`1,\alpha,\ldots,\alpha^{b-1}`$ are independent over $`\mathbb Q(u)`$, a selection is dissociated exactly when its indices $`i`$ at each $`s`$ are dissociated at $`u`$. Applying the definition of $`D(u)`$ in each of the $`b`$ classes and summing up to the ends of the triangular blocks gives the upper bound in (1) for every fixed $`b`$. Periodic dissociated selections at $`u`$ have densities approaching $`D(u)`$. [Periodic approximation by a norm bound](periodic-dissociated-powers-and-the-mahler-gap.md#repeating-finite-certificates)

Fix such a selection with period $`k`$, represented by $`W\subseteq\mathbb Z/k\mathbb Z`$ of density $`\delta>0`$. Initially select $`ib+s`$ if $`i+s\bmod k\in W`$. Each class $`s`$ uses a translate of the dissociated set. In each row of $`b`$ consecutive sites with the same $`i`$, any interval of length $`l`$ has $`\delta l+O(k)`$ sites. Hence the count in a length-$`j`$ interval is $`\delta j+O(k(2+j/b))`$.

Let $`J=\lfloor b^{1/6}\rfloor`$. For large $`b`$ the first $`J`$ blocks fit in row zero. Reserve the first $`\lceil\delta j\rceil`$ sites in each, and change the phase in each of these distinct classes $`s`$ to include its reserved site. There are $`O(J^2)`$ changed classes. Later intervals wholly in row zero lose no sites, since that row visits each class only once. In any other block $`j\gg\sqrt b`$. In one class a phase change alters an interval count by at most $`2k`$, by removing complete periods. The density in these blocks is at least $`\delta-O_k(b^{-1/6})`$. The early reserved blocks attain density at least $`\delta`$, and the untouched row-zero blocks with $`j>J`$ satisfy the same lower estimate. Taking first $`b\to\infty`$ and then the supremum of the periodic densities proves (1).

At Lehmer's degree-ten Salem number $`\lambda=1.17628\ldots`$, every fifth power is dissociated because $`\lambda^5>2`$. Thus (1) gives a limiting block rate at least $`(\log2)/5=0.13862\ldots`$, while $`(\log\lambda)/2=0.08117\ldots`$. Eligible radical degrees are unbounded. For all sufficiently large odd primes $`b`$, Northcott finiteness precludes $`\lambda`$ being a $`b`$th power in its fixed number field, and the binomial irreducibility criterion applies. The degree-$`10b`$ radical then has $`b`$ expanding conjugates, each of modulus $`\lambda^{1/b}`$. [Vahlen–Capelli binomial criterion, Theorems 8.1 and 8.2](https://arxiv.org/pdf/0904.3057#page=27)

## Uniformity over radical degrees at a near-one Salem source

Write $`d=\deg\lambda`$ and $`q=\lceil(\log2)/H\rceil`$. As $`H\to0`$, the degree tends to infinity by Northcott finiteness, and Dobrowolski's lower bound gives $`q=O((\log d/\log\log d)^3)`$. In particular $`d/q^A\to\infty`$ for every fixed $`A`$. In each class $`s`$ we may select a progression of indices $`i`$ of stride $`q`$ since $`\lambda^q\ge2`$. We construct a selection giving at least $`(1-O(1/q))j/q`$ sites in every $`I_j`$, with an absolute implied constant. [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401)

Start with a periodic selection whose gaps in the original positions are at most $`q+1`$. Put $`g=\gcd(b,q)`$, $`m=b/g`$ and choose

```math
       e_i=iq+\lfloor i/m\rfloor\pmod{bq},\qquad 0\le i\lt b.
```

Writing $`i=hm+s`$ with $`0\le s<m`$ gives $`e_i\equiv sq+h\pmod b`$. For each $`h`$ these are the residues congruent to $`h`$ modulo $`g`$. There is thus one selected position modulo $`bq`$ in every class modulo $`b`$. The nonwrapping gaps are $`q`$ or $`q+1`$, and the wrapping gap is $`q-g+1`$. Every length-$`j`$ interval contains at least $`\lfloor j/(q+1)\rfloor`$ sites.

If $`b\le q^{10}`$, let $`K`$ be maximal with $`K(K+1)/2\le bd`$. In each $`j\le K`$ keep the first $`\lceil j/q\rceil`$ sites. All early choices are independent in the power basis of $`\mathbb Q(\alpha)`$. Starting at $`a_{K+1}`$ use the displayed periodic selection translated by $`a_{K+1}`$. The distance from the last selected early site to $`a_{K+1}`$ is $`K-\lceil K/q\rceil+1\ge K/2`$. In each class the gap in the indices of the powers of $`\lambda`$ is at least $`K/(2b)-1`$, which is much larger than $`q\log q`$ uniformly since $`K\asymp\sqrt{bd}`$ and $`b\le q^{10}`$. If the last early index in the class is $`v`$, every early difference there, after removing the common factor $`\alpha^s`$, has modulus at most $`\lambda^v/(1-\lambda^{-1})`$. Since $`H\asymp1/q`$, this is strictly smaller than the first selected late power of $`\lambda`$ for all sufficiently small $`H`$. Each later selected power in that class dominates the early difference and the sum of the intervening selected powers by $`\lambda^q\ge2`$. A class containing a differing late bit therefore has nonzero difference, and the field basis separates the classes. Differences confined to early bits are separated by the original power basis. For $`j>K`$ the lower count $`\lfloor j/(q+1)\rfloor`$ suffices since $`K\gg q^2`$.

If $`b>q^{10}`$, put $`J=q^2`$. The first $`J`$ blocks lie entirely before $`b`$. Reserve the first $`\lceil j/q\rceil`$ sites of each, using $`O(q^3)`$ distinct classes modulo $`b`$. In each reserved class shift its single progression of period $`bq`$ to start at the reserved site. This retains dissociation in every class and loses no sites in later intervals wholly before $`b`$. A change in one progression costs at most one site in any interval. Every block reaching position $`b`$ has length $`j\gg\sqrt b`$, so the loss of $`O(q^3)`$ sites there is $`O(q^4/\sqrt b)=O(1/q)`$ relative to $`j/q`$. For all $`j>J`$, rounding $`j/(q+1)`$ down costs another $`O(1/q)`$ in relative terms. This proves the uniform site count in both ranges.

Since $`qH\in[\log2,\log2+H)`$, the block rate is at least $`(1-O(H))H`$. For each fixed pair $`(\lambda,b)`$, a rate valid at every stopping index cannot exceed $`H`$. Indeed the irreducible substitution preserves the Mahler measure, and the fixed-degree embedding box bounds the logarithm of the full binary support at width $`N`$ by $`NH+O_{\alpha}(\log(2N))`$. The same selection through $`N`$ positions gives a product in $`\mathbb F_p`$ at any root reduction whenever $`N^{bd}e^{(N-1)H}<p`$, by the integral norm of every nonzero signed difference. [Embedding bound for finite digit sets](independent-triangular-blocks-in-one-prime-field-subset-sum-list.md#volume-bounds-for-the-finite-digit-support)

## Uniform sampling collides across two neighboring blocks

Fix a nontorsion unit $`x`$ admitting a nonzero signed relation. Set $`s_j=|S_j(x)|`$, where $`S_j(x)`$ is the binary support at width $`j`$, and $`h=\lim_{j\to\infty}(\log s_j)/j`$ by subadditivity. For $`c>h/2`$, suppose the alphabets in neighboring blocks of lengths $`j`$ and $`j+1`$ each have the marginal law of a uniform subset of $`\lceil e^{cj}\rceil`$ and $`\lceil e^{c(j+1)}\rceil`$ distinct native values, respectively, at widths where these sizes exist. Their joint product is noninjective with probability tending to one as $`j\to\infty`$. This holds for every coupling of the two marginals. Every source with $`h<\log2`$ has a signed relation, since otherwise $`s_j=2^j`$ at every width.

Trim a signed relation to $`F(T)=a_0+TG(T)`$ with $`a_0=\pm1`$ and $`l=\deg F\ge1`$. In the left block, toggling the last bit gives at least $`s_{j-1}\ge s_j/2`$ pairs with difference $`x^{j-1}`$. In the right block choose the two length-$`l`$ binary patterns whose difference is $`G(x)=-a_0/x`$, and append the same arbitrary tail to both. This gives at least $`s_{j+1-l}\ge 2^{-l}s_{j+1}`$ pairs at that difference for $`j+1\ge l`$. Each difference is nonzero, and its directed translates are distinct unordered pairs in the torsion-free additive group. A fixed nonzero difference gives a graph of maximum degree two, so at least a third of its edges can be retained as a matching. After multiplying the right block by $`x^j`$ the two differences agree up to sign. One complete matched pair in each alphabet gives two distinct tuples with the same scalar sum.

For a matching of at least $`\epsilon n`$ edges on $`n`$ points, a uniform $`k`$-subset misses every complete edge with probability at most

```math
            \exp(-\epsilon k^2/(4n))+\exp(-c_0 k)
```

for an absolute $`c_0>0`$. Select points independently at probability $`k/(2n)`$ and extend the resulting set uniformly to size $`k`$ whenever its size permits. Complete matching edges in the initial set are independent, and exceeding $`k`$ has the stated binomial tail bound. Apply this estimate to both blocks. In each $`k^2/n\to\infty`$ by $`2c>h`$. The probability of either failure tends to zero, proving the claim.

The matching proof also holds directly in every odd prime field at a nonzero root of $`F\bmod p`$. A nonzero difference still gives distinct unordered translates because it has order greater than two. Thus along varying primes and widths, if $`l`$ is fixed and each sampled alphabet size squared divided by its own modular support size tends to infinity, the same two-block collision has probability tending to one.
