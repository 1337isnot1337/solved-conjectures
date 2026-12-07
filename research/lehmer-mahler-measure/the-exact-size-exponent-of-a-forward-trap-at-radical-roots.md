# The exact size exponent of a forward trap at radical roots

Let $`\beta`$ be a nontorsion algebraic unit and $`\alpha^d=\beta`$ with $`[\mathbb Q(\alpha):\mathbb Q(\beta)]=d`$. On the number field of either multiplier $`y`$ use the two arrows $`z\mapsto yz`$ and $`z\mapsto yz+1`$. For a finite nonempty vertex set $`A`$ write $`P_{y,A}`$ for the transition matrix killed on leaving $`A`$. Put $`K_y(r)=\min\{|A|:r(P_{y,A})\ge r\}`$, with value infinity if necessary. The digit probabilities are $`1-q,q`$, where $`0<q<1`$.

For fair digits suppose $`\ell`$ is the first width at which two distinct binary words have the same endpoint at $`\beta`$ from zero. Then for every integer $`d`$ as above and every $`1/2<r\le2^{1/\ell-1}`$,
```math
 \max\!\left\{d(\ell-1),(2r)^{d(\ell-1)}\right\}
 \le K_\alpha(r)
 \le 16 d\ell\,(2r)^{d(\ell-1)}.                                           \tag{1}
```
In particular the exact limit of $`d^{-1}\ln K_\alpha(r)`$ at fixed $`r`$ throughout this interval is $`(\ell-1)\ln(2r)`$, along all full-degree radicals as $`d\to\infty`$. When $`0<r-1/2=O(1/d)`$, a set of order $`d`$ vertices is necessary and sufficient, with constants depending on $`\ell`$ and the constant in the upper bound on $`r-1/2`$.

For example the golden ratio has $`\ell=3`$, and the plastic unit, the real root of $`T^3-T-1`$, has $`\ell=4`$. Their defining polynomial gives the collision and its degree excludes all shorter ones. Their respective exponents are $`2\ln(2r)`$ through $`r=2^{-2/3}`$ and $`3\ln(2r)`$ through $`r=2^{-3/4}`$. Every fixed nontorsion unit has full-degree radicals of arbitrarily large degrees: for a prime $`d`$, if $`[\mathbb Q(\alpha):\mathbb Q(\beta)]=j<d`$, the relative norm $`z`$ of $`\alpha`$ satisfies $`z^d=\beta^j`$. Bézout gives a $`d`$-th root of $`\beta`$ in $`\mathbb Q(\beta)`$. These roots would have bounded degree and positive Weil height tending to zero for infinitely many $`d`$, contrary to Northcott's finiteness theorem.

## Minimum entropy and the coordinate decomposition

Identify $`\sum_{j<d}z_j\alpha^j`$ with its unique vector of coefficients in $`\mathbb Q(\beta)`$. The update with digit $`b`$ becomes
```math
         (z_0,\ldots,z_{d-1})
           \longmapsto(\beta z_{d-1}+b,z_0,\ldots,z_{d-2}).
```
In a sweep of $`d`$ successive steps exactly one $`\beta`$-update occurs on each coordinate. Let $`E_m(y)`$ be minus the logarithm of the largest atom of a width-$`m`$ word, and set $`E_0=0`$. Independent digits give the exact identity
```math
 E_{dm+j}(\alpha)=(d-j)E_m(\beta)+jE_{m+1}(\beta)
                       \qquad(0\le j\lt d).                                \tag{2}
```
In particular the limiting rates $`e(y)=\lim_m E_m(y)/m`$ agree, for every bias. The limit exists by concatenating largest atoms. The Mahler measures also agree in this full-degree extension: every conjugate of $`\beta`$ has all its $`d`$-th roots among the conjugates of $`\alpha`$.

For a box $`B^d`$, the killed $`d`$-step matrix is exactly $`P_{\beta,B}^{\otimes d}`$. Intermediate survival means each updated coordinate stays in $`B`$. Thus the spectral radius at $`\alpha`$ on $`B^d`$ equals that at $`\beta`$ on $`B`$. Conversely a row surviving on a $`k`$-vertex set in $`dm`$ steps has mass at most $`k e^{-dE_m(\beta)}`$ by its endpoint law. Hence
```math
 \left(\sup_{m\ge1}r^m e^{E_m(\beta)}\right)^d
             \le K_\alpha(r)\le K_\beta(r)^d.                              \tag{3}
```
With $`a=\max(q,1-q)`$, the term $`m=1`$ gives the lower bound $`(r/a)^d`$. Every $`r<e^{-e(\beta)}`$ is attained or exceeded on some fixed finite $`B`$: choose $`m`$ with $`e^{-E_m(\beta)/m}>r`$, and close all words attaining a largest atom at their common fixed start. Repeating those loops gives a finite set with the required radius. Thus any fixed $`a<r<e^{-e(\beta)}`$ requires exponentially many vertices in $`d`$, although both the limiting largest-atom rate and the Mahler measure stay fixed. [Closed walks and the row bound](closed-binary-walks-and-the-spectral-radius-on-small-sets.md)

## Staggering two closed words across the radical coordinates

At $`\beta`$ all $`\ell-1`$ bits are free. At $`\alpha`$ all $`d(\ell-1)`$ bits are therefore free since the individual coordinates are independent. Substitution of $`T^d`$ into their first signed collision at $`\beta`$ gives a collision of width $`d(\ell-1)+1`$ at $`\alpha`$, proving that this is its first collision width. Using $`m=\ell-1`$ in (3) gives the exponential lower bound in (1).

For the linear bound, consider a strongly connected component of $`k`$ vertices with two internal arrows at a vertex $`u`$. Any component with radius greater than $`a=\max(q,1-q)`$ has such a vertex. Take a simple directed cycle $`C`$ through $`u`$. Start along the other arrow and take a shortest continuation back to the cycle, ending at $`v`$. This path $`Q`$ has all its interior vertices distinct and outside $`C`$. Write $`P,R`$ for the two successive segments of $`C`$ from $`u`$ to $`v`$ and back to $`u`$, taking $`P=C`$ and $`R`$ empty if $`u=v`$. The two closed walks $`PR`$ and $`QR`$ begin with different digits. Traversing them in either order gives the same endpoint. Canceling the common suffix $`R`$ by injectivity yields two distinct words $`PRQ,QRP`$ with equal endpoint and length $`|C|+|Q|\le k+1`$. The first collision width thus gives $`k\ge d(\ell-1)`$.

The two words have equal Hamming weight. More precisely, let $`h`$ be the period of the component, the gcd of its closed walk lengths. The lengths of $`PR`$ and $`QR`$ are multiples of $`h`$, so the words before cancellation have matching digit counts in each residue class modulo $`h`$. The same holds after deleting their common suffix. Their signed difference polynomial $`F`$ is nonzero, has degree at most $`k`$ and is divisible by $`T^h-1`$. In characteristic zero the minimal polynomial of a nontorsion algebraic multiplier $`y`$ also divides $`F`$ and is coprime to $`T^h-1`$. Every such component consequently has at least $`[\mathbb Q(y):\mathbb Q]+h`$ vertices.

Choose two colliding $`\ell`$-digit words at $`\beta`$. They close at the same starting point since $`\beta^\ell\ne1`$. At phase zero their common state is $`z`$, and at each phase $`j=1,\ldots,\ell-1`$ use the at most two states on the two loops after $`j`$ steps. Whenever phase zero is reached, either complete word may be chosen for the next $`\ell`$ steps.

Put $`m=\lceil\ell d\log_2(2r)\rceil`$, so $`1\le m\le d`$. Give $`m`$ coordinates these two loops and keep the remaining coordinates at zero by emitting zero. In the order in which a full sweep visits the active coordinates, give them starting phases $`0,1,\ldots,\ell-1,0,1,\ldots`$. At each time allow all combinations of the prescribed phase states, with the coordinates in their positions after the cyclic update. The union $`A`$ of these boxes through $`d\ell`$ steps works at every later time because the schedule repeats.

After any number of full sweeps and one partial sweep, each starting phase has advanced by the number of full sweeps, with one extra advance on an initial segment of the active coordinates. Before that extra advance, each phase occurs at least $`\lfloor m/\ell\rfloor`$ times. On an initial segment of the round-robin list the counts of any two phases differ by at most one. The extra advances therefore leave at least $`\lfloor m/\ell\rfloor-1`$ coordinates at phase zero. The remaining active coordinates each have at most two choices. It follows that
```math
 |A|\le d\ell\,2^{m-\lfloor m/\ell\rfloor+1}
     \le 16d\ell\,(2r)^{d(\ell-1)}.
```
To bound survival, choose an arbitrary starting branch for each intermediate phase. Over $`N`$ steps each active coordinate receives at least $`\lfloor N/d\rfloor`$ updates. Even after fixing the incomplete initial and final pieces, at least $`N/(d\ell)-3`$ whole loops per active coordinate can be chosen independently. Different choices give different chronological binary words, each with probability $`2^{-N}`$, and all these paths stay in $`A`$. The maximum row sum of $`P_{\alpha,A}^N`$ is therefore at least $`2^{-N}2^{mN/(d\ell)-3m}`$. Taking $`N`$-th roots proves $`r(P_{\alpha,A})\ge2^{m/(d\ell)-1}\ge r`$ and completes (1).

For each fixed radical, (1) holds at every sufficiently large degree-one prime reduction as well. Native nonzero differences of width $`d(\ell-1)`$ have finitely many nonzero integer norms, so this entire free block remains free. Its length yields both lower bounds by the same arguments. The trap constructed above uses only finitely many field vertices; away from their denominators, each permitted native path remains permitted after reduction. Different bit words remain different labeled paths for counting survival. Thus its image in the prime field supplies the upper bound even if some vertices merge.

## The limiting size cost for any radius

For each integer $`j\ge1`$, define $`K_j(r)`$ on the rotating $`j`$-coordinate model over $`\mathbb Q(\beta)`$ using the update preceding (2), even when a field radical of degree $`j`$ is unavailable. Then $`K_1(r)=K_\beta(r)`$. For every $`0<r\le1`$, with the convention $`\ln\infty=\infty`$,
```math
 C_\beta(r):=\lim_{d\to\infty}\frac{\ln K_d(r)}{d}
         =\inf_{j\ge1}\frac{\ln K_j(r)}{j}.                                \tag{4}
```
This also gives the limit along full-degree field radicals; the infimum uses the coordinate models at all integer dimensions. The cost is nondecreasing in $`r`$ and convex as a function of $`\ln r`$ on its finite domain. Formula (1) evaluates it explicitly up to the first-collision radius.

To prove (4), split the sweep of $`d`$ coordinates into consecutive blocks of lengths $`j_1,\ldots,j_v`$. In block $`i`$ fix a finite trap $`A_i`$ of radius $`r_i`$ in its own rotating model. Start with the product of the traps. Every time a coordinate in a block is updated, rotate the frame of that block by one position. In these frames each block takes its own ordinary steps, and the other blocks keep their states. At each of the $`d`$ possible stages of the global sweep, the permissible configurations constitute a coordinate permutation of the initial product. Use their union as the physical trap. After a complete sweep all frames return to their initial positions. On the initial product the restricted $`d`$-step matrix dominates the tensor product of the individual killed matrices raised to powers $`j_i`$: the independent digit strings staying in each block supply all entries of that tensor product. Therefore the union has size at most $`d\prod_i|A_i|`$ and radius at least $`\prod_i r_i^{j_i/d}`$.

If one $`K_j(r)`$ is finite, project such a trap onto all its coordinates and let $`B`$ be the union of their images. The trap is contained in $`B^j`$, whose radius is that of the one-coordinate trap $`B`$. Hence $`K_1(r)`$ is finite, and the converse follows by taking products. For fixed $`j`$ use $`\lfloor d/j\rfloor`$ blocks of length $`j`$ and fewer than $`j`$ one-coordinate blocks for the remainder, all with radius at least $`r`$. The product estimate bounds the limit superior by $`j^{-1}\ln K_j(r)`$. The infimum in (4) bounds the limit inferior. This includes the endpoint $`r=e^{-e(\beta)}`$ whether it is attained on a finite trap or not; at larger radii (3) gives infinite cost.

Finally, for two attainable radii $`r_1<r_2`$, choose block lengths with costs per coordinate arbitrarily close to (4) at each radius. For $`0<\lambda<1`$ put as many first-type blocks as will fit in $`\lambda d`$ coordinates, fill the remainder with second-type blocks and use one-coordinate traps at $`r_2`$ for the last incomplete block. The proportion at the lower radius is at most $`\lambda`$ and tends to $`\lambda`$. The product estimate gives
```math
 C_\beta(r_1^{\lambda}r_2^{1-\lambda})
       \le \lambda C_\beta(r_1)+(1-\lambda)C_\beta(r_2).
```
