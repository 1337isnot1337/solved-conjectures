# How many states recognize a binary collision in a given order?

Take two independent fair binary words on an indexed list $`a_1,\ldots,a_n`$ in an abelian group. Their digit differences $`D_i`$ have probabilities $`1/4,1/2,1/4`$ on $`-1,0,1`$. A *bridge* satisfies $`\sum_i a_iD_i=0`$. Write $`u(S)`$ for the bridge probability on a subset $`S`$ and $`u_n`$ for the full list. Fix the order in which the sites are read.

A layered graph starts at a designated state and reads one digit per edge. It accepts a word if some path with those labels reaches a designated terminal state. Every accepted word must be a bridge. Let $`W_\rho`$ be the least possible maximum number of states at a layer for a graph accepting at least fraction $`\rho`$ of the bridge probability, with $`0<\rho\le1`$. The graph may be nondeterministic and omit transitions. The same bounds hold when the graph reads the two bits separately as one of four paired labels per site. Equal endpoints for the two full words form the acceptance condition, so zero is the only accepted endpoint difference.

**A slow power list whose first signed return has long span requires exponentially many states in that span.** More generally, partition the read order into consecutive nonempty blocks $`S_1,\ldots,S_b`$. If $`k_j`$ states occur at the boundary following block $`j`$, then
```math
             \rho u_n\le\prod_{j=1}^{b-1} k_j\prod_{j=1}^b u(S_j).       \tag{1}
```

Every state on an accepting path determines one group sum of all preceding differences. Append the same completing suffix to any two prefixes reaching that state. Both sums must cancel the suffix sum. Thus the boundary states fix one difference sum on every block, using zero at the two ends. By Cauchy–Schwarz on the two binary endpoint laws, the difference probability on a block is largest at zero. The blocks are independent before conditioning. Summing over state tuples gives (1), even when a word has several accepting paths. [One-cut estimate for the two walks](where-the-two-original-walks-travel-on-a-first-meeting-bridge.md#the-necessary-size-at-base-two)

Let $`2\le\ell\le n`$ be the least span of a nonzero signed return in the given order, counting both end sites. With $`b=\lceil n/(\ell-1)\rceil`$, all blocks of length at most $`\ell-1`$ are binary-injective. Hence $`W_\rho\ge(\rho\,2^n u_n)^{1/(b-1)}`$. If $`-\ln u_n=o(n)`$, $`-\ln\rho=o(n)`$ and $`\ell\to\infty`$, this gives $`\ln W_\rho\ge(\ln2-o(1))(\ell-1)`$. For a power list read chronologically put $`E_j=-\ln u_j`$. When $`t\mid n`$, equal blocks give $`E_t\le(t/n)(E_n-\ln\rho)+(1-t/n)\ln W_\rho`$. A small graph capturing collisions thus forces a quantitative density of shorter collisions.

## Which components cross a reading position?

Join two sites when they belong to a nonempty signed return with no proper nonempty zero subsum keeping its signs. Take the connected components $`\mathcal B`$, including isolated sites. Every bridge splits into bridges on these components: repeatedly remove a minimal nonempty zero subsum of its nonzero digits until none remain. Conversely, concatenating choices of a bridge on each component always gives a bridge. Two ordinary binary words have equal endpoints exactly when they have equal endpoints separately on every component. Replacing one component at a time therefore connects each endpoint fiber by changes in at most $`M`$ bits whenever every component has at most $`M`$ sites.

At read time $`t`$ let $`C_{B,t}`$ be the sum of the already read differences in $`B`$, conditioned on a bridge in $`B`$. Write $`w_t`$ for the number of components with both read and unread sites and $`w=\max_t w_t`$. Under the full bridge law the $`C_{B,t}`$ are independent. Distinct tuples in the product of their supports have distinct sums in the group. Indeed, use the prefix of a bridge realizing the first tuple and the completing suffix of a bridge realizing the second. If the tuples have equal total sums, this is a bridge. Its component sums must all vanish, so the two prefix tuples coincide.

A straddled component has a minimal return crossing its split, by connectivity. Its restriction to the read side has nonzero sum by minimality. Both that return extended by zeros and the all-zero word have unconditional probability at least $`4^{-M}`$ on the component, and conditioning on a bridge only increases their probabilities. It follows that the largest atom of $`C_{B,t}`$ is at most $`1-4^{-M}`$. Independence and the state argument give
```math
 \rho(1-4^{-M})^{-w}\ \le\ W_\rho\ \le\ W_1
 =\max_t\prod_{B\in\mathcal B}|\mathop{\mathrm{supp}} C_{B,t}|
 \ \le\ 3^{Mw}.                                                         \tag{2}
```

For the equality, an exact graph must represent every completable partial sum. Conversely take those sums as states, updating by the current signed digit times its site value and accepting only zero. A wholly read or wholly unread component contributes just one possibility.

There is a sharp rate for fixed $`M`$ even when some bridges may be discarded. Entropies below are Shannon entropies in natural units under the component bridge law. Put $`h_*=\max_t\sum_B H(C_{B,t})`$. For $`0<\rho<1`$,
```math
\begin{aligned}
 h_*-M\ln4\sqrt{\tfrac w2\ln(2/\rho)}+\ln(\rho/2)
     &\le \ln W_\rho
\\   &\le h_*+M\ln4\sqrt{\tfrac w2\ln((n+1)/(1-\rho))}.
\end{aligned}                                                           \tag{3}
```

At each layer the negative log probability of the actual partial sum is a sum of at most $`w`$ independent terms in $`[0,M\ln4]`$. This uses tuple injectivity and the fact that some difference word of probability at least $`4^{-M}`$ contributes to each positive atom. At the maximizing layer Hoeffding's inequality puts probability at most $`\rho/2`$ below the mean minus the lower deviation in (3). A set catching mass $`\rho`$ must include at least $`(\rho/2)`$ divided by the maximum remaining atom. For the upper bound keep states with negative log probability at most their layer mean plus the upper deviation. The conditional probability of ever leaving the retained sets is at most $`1-\rho`$ by Hoeffding and the union bound. The restricted graph remains sound. If $`w=0`$, one state at each layer suffices.

## Allowing false positives

The exponential cost in (3) still holds at fixed positive precision and recall. Drop the condition that every accepted word is a bridge. Let $`a`$ be the probability of acceptance on the original independent bits. At any fixed read cut let $`q_z`$ be the probability of partial sum $`z`$ conditioned on a bridge, and $`\pi_z`$ the probability that the graph accepts such a bridge given that partial sum. If there are $`K`$ states at the cut, then
```math
                   \frac{Ka}{u_n}\ \ge
                   \ \left(\sum_z\sqrt{q_z}\,\pi_z\right)^2.              \tag{3a}
```

Write $`\alpha_z,\beta_z`$ for the unconditional probabilities that the prefix has sum $`z`$ and the suffix has sum $`-z`$. For every $`z`$ with $`d_z=\alpha_z\beta_z=u_nq_z>0`$, independently draw a prefix and a suffix from those two conditional laws, independently also between different $`z`$. If their matched word is accepted, assign $`z`$ to a state witnessing that acceptance; otherwise leave it unassigned. Two assigned labels in the same state bin force both crossed words to be accepted. Thus the expected sum of $`\alpha_z\beta_y`$ over ordered labels in a common bin, including equal labels, is at most $`a`$. Each sampled crossed word has the correct conditional law at its respective two sums. Symmetrizing by the arithmetic-geometric mean inequality bounds the sum from below by $`\sum_I(\sum_{z\in I}\sqrt{d_z})^2`$, over the state bins $`I`$. Cauchy–Schwarz over the bins and Jensen over the samples prove (3a). Averaging also permits an independent random choice of the graph with the same width bound.

If recall is at least $`\rho>0`$ and precision is at least $`\gamma>0`$, then $`a/u_n\le1/\gamma`$. At the maximizing cut in (3), put $`b=M\ln4\sqrt{(w/2)\ln(2/\rho)}`$. The labels with $`q_z\le e^{-h_*+b}`$ contribute at least $`\rho/2`$ to the recall. Consequently (3a) gives $`\ln K\ge h_*-b+\ln(\gamma\rho^2/4)`$. The sound construction in (3) still supplies the upper bound. In particular the sharp positive limit in (4) holds for this larger class of graphs at every fixed positive recall and precision.

The multicut bound (1) also survives errors, replacing each $`k_j`$ by $`k_j/(\rho\gamma)`$ at positive recall $`\rho`$ and precision $`\gamma`$. Indeed let $`r_z=q_z\pi_z/\rho`$ be the carry law among true accepted bridges, using the actual recall and precision so $`a/u_n=\rho/\gamma`$. Jensen's inequality in (3a) gives $`\ln K\ge\ln(\rho\gamma)-\sum_z r_z\ln q_z\ge\ln(\rho\gamma)+H(r)`$. Conditioned on true acceptance the tuple of all boundary carries has each atom at most $`\prod_i u(S_i)/(\rho u_n)`$, since it determines all block sums before conditioning. Its entropy is at most the sum of the marginal entropies, proving the claim. In particular a fixed positive precision and recall leave the leading long-span lower bound $`(\ln2-o(1))(\ell-1)`$ for $`\ln W`$ valid also for graphs that accept some false collisions.

## Slow prime-field power sums can require exponentially many states

Take Lehmer's real Salem unit $`\tau=1.17628\ldots`$. For every fixed $`\epsilon>0`$, a positive proportion of primes in every sufficiently large dyadic interval admit a mark $`x`$ of order above $`\sqrt p`$ such that at $`n=\lceil\log_2p\rceil`$ the binary support has size at most $`p^{\log_2\tau+\epsilon}`$. Every endpoint fiber is connected by changes in a bounded number of digits. Nevertheless, **in chronological order a sound graph catching even half the collision probability needs exponentially many states in $`n`$**. A prescribed reordering admits bounded width and recognizes all collisions. The constants may depend on $`\epsilon`$. This holds for each fixed nontorsion unit $`\beta`$ with $`H=\ln M(\beta)<(\ln2)/2`$, replacing $`\log_2\tau`$ by $`H/\ln2`$.

Fix a sufficiently large integer $`m`$ and $`0<\theta<1`$. Write $`N=\lfloor\log_2X\rfloor`$ on the dyad $`X<p\le2X`$, and by the prime number theorem choose a prime $`k`$ with $`N/k\to m+\theta`$. For a root $`\alpha^k=\beta`$ the $`k`$ residue classes of exponents modulo $`k`$ give independent coordinates over $`\mathbb Q(\beta)`$. Indeed a relative degree $`e<k`$ makes $`\beta^e`$ a $`k`$-th power by the relative norm, and then so is $`\beta`$ by Bézout. Northcott finiteness and nontorsion exclude this for arbitrarily large primes $`k`$. The residue classes have lengths $`m,m+1`$, with the longer ones first. The resulting binary partition transfers exactly to the prime field by the following bounds. [Linear radical window and reduction](when-the-odd-part-misses-the-first-meeting-of-two-binary-walks.md#simultaneous-cancellation-for-a-linear-window-of-boundary-states)

The log size of the native binary support through width $`N+2`$ is at most $`(N+2)H+O_\beta(k\ln(2+(N+2)/k))`$. In every class count algebraic integers in the conjugate box with radii $`O_\beta((2+j)\max(1,|\sigma\beta|)^j)`$ for $`j`$ digits, enlarging the box by a fixed fundamental cell before taking its volume. For large fixed $`m`$ this gives the stated support exponent. Since $`2H<\ln2`$, there are at most $`X^{1-\delta}`$ pairs of native endpoint representatives for some $`\delta>0`$. Each nonzero difference of representatives has integral norm of log size at most $`k\deg(\beta)\ln(N+2)+(N+2)H`$, giving only $`O_\beta(\ln(N+2))`$ dyadic prime divisors. Off those primes the full binary partition survives reduction at both possible widths $`N+1,N+2`$. A positive dyadic proportion admit a degree-one reduction of $`\beta`$ of order above $`\sqrt p`$. Deleting $`p\equiv1\bmod k`$ costs $`O(X/(k\ln X))`$ primes by Brun–Titchmarsh. In the remaining fields the unique $`k`$-th root of the chosen reduction gives a reduction of $`\alpha`$ with the same order. [High-order degree-one reductions](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)

For the sharp chronological exponent let $`H_{l,j}`$ be the entropy of the partial sum $`\sum_{i<j}D_i\beta^i`$ conditioned on $`\sum_{i<l}D_i\beta^i=0`$, where indices start at zero. Put $`l(z)=m+\mathbf1_{z<\theta}`$ and $`j(z,s)=|\{i\in\mathbb Z:0\le i<l(z),\ i+z<s\}|`$ for $`0\le z<1`$. Along these marked dyads, for every fixed $`0<\rho<1`$,
```math
 \frac{\ln W_\rho}{k}\longrightarrow
 \max_{0\le s\le m+\theta}\int_0^1 H_{l(z),j(z,s)}\,dz\ >0.           \tag{4}
```

Apply (3) with the residue classes as blocks. Its proof applies to any partition on which being a bridge is equivalent to being a bridge on every block. The exact binary partition also identifies all completable native partial sums after reduction. Combine a prefix of the first bridge with a completing suffix of a second prefix having the same modular sum. This is a modular bridge and hence a native bridge. Chronologically the class with residue $`i`$ reads its digits at sites $`i,i+k,\ldots`$. At normalized time $`s=t/k`$ its prefix count is thus $`j(i/k,s)`$ with $`\theta`$ replaced by $`(n-mk)/k`$. Consequently the layer means divided by $`k`$ converge uniformly to the integral, since there are only a bounded number of interval endpoints. The error in (3) is $`O_m(\sqrt{k\ln n})=o(k)`$.

A nonzero signed return at $`\beta`$ exists because $`H<\ln2`$ and the conjugate-box count applies there. For large enough $`m`$, place one such return across the same integer cut in each class, with only its first nonzero digit before the cut. This gives a nonzero partial sum in addition to the zero word, both with positive probability. Both class lengths therefore have positive entropy at that cut. In contrast, reading whole classes consecutively requires at most $`3^{m+1}`$ states at each layer, and replacing one class in an endpoint fiber changes at most $`m+1`$ bits.

## The cost of prescribing every first-meeting time

Read the powers in chronological order. Let $`f_j`$ be the unconditional probability of the first positive meeting at time $`j`$ for two independent walks starting together. In particular $`f_1=1/2`$. Write $`E=-\ln u_n`$, $`h=E/n`$, and let $`g`$ be the first length $`2\le j\le n`$ with $`f_j>0`$. Put $`g=n+1`$ if there is none. Given a bridge at time $`n`$, record the ordered list $`\mathbf l=(l_1,\ldots,l_k)`$ of all its successive first-meeting times, measured from the preceding meeting. Its unconditional probability and cost are $`\prod_i f_{l_i}`$ and $`R(\mathbf l)=-\sum_i\ln f_{l_i}`$. Independence across the prescribed cuts gives the product, since a meeting resets the difference to zero. [First-meeting probabilities](when-two-binary-affine-walks-first-meet-again.md#what-a-slow-bridge-contains-at-the-same-multiplier)

Let $`\lambda_g>0`$ be the unique solution of $`(1-e^{-\lambda_g})^2=e^{-g\lambda_g}`$. Then $`\lambda_g\ll\ln(2g)/g`$. For every $`z\ge0`$ the conditional bridge law satisfies

```math
\begin{aligned}
 0&\le \min_{\mathbf l}R(\mathbf l)-E\le n\lambda_g,
 \\ \Pr\bigl(R(\mathbf l)> E+n\lambda_g+z\mid\text{bridge}\bigr)&\le e^{-z}.
\end{aligned}                                                           \tag{5}
```

Every allowed part belongs to $`\{1\}\cup[g,\infty)`$. The weights $`e^{-\lambda_g j}`$ on this larger set sum to one. By induction on length, the total weight of all compositions of $`n`$ with such parts is at most one. Each has weight $`e^{-n\lambda_g}`$, so there are at most $`e^{n\lambda_g}`$ schedules. Their conditional probabilities are $`e^{E-R(\mathbf l)}`$, proving both statements. The order bound on $`\lambda_g`$ follows by substituting $`4\ln(2g)/g`$ as an upper bound in the defining equation. For $`g=n+1`$ there is just the all-singleton schedule, with $`R=E=n\ln2`$.

Now fix $`C,\kappa>0`$, take $`n=\lceil C\ln p\rceil`$ and assume $`\mathop{\mathrm{ord}}_p(x)\ge\kappa n`$. Along any sequence with $`h\to0`$, for some $`c=c(C,\kappa)>0`$ and all sufficiently large primes,
```math
        g\ge \exp\!\left(c h^{-1/3}\ln(2/h)\right).                    \tag{6}
```
Indeed the negative log peak atom of the binary word is at most $`E`$, since its collision probability is at most its peak. The observed-atom inverse constructs a marked monic irreducible unit polynomial $`P`$ at a lattice slope cutoff $`w\gg_C 1/h`$. Its logarithmic Mahler measure is $`O_C(h)`$. The native cyclotomic prefix estimate in that proof excludes torsion at $`\mathop{\mathrm{ord}}_p(x)\ge\kappa n`$ for small $`h`$. Every signed return on at most $`e^{2w}`$ sites in the observed window is divisible by $`P`$ over the integers. Its coefficient vector has norm at most $`e^w`$ after zero padding, and the high projection lattice has no nonzero vector of norm at most $`e^w`$. The low polynomial space is contained in the multiples of $`P`$. By Dobrowolski's bound the degree $`d`$ of $`P`$ satisfies $`\ln d\gg_C h^{-1/3}\ln(2/h)`$: apply $`\ln M(P)\gg(\ln\ln d/\ln d)^3`$ and invert for large $`d`$. Any nontrivial first-meeting word of length $`t\le e^{2w}`$ thus gives a nonzero multiple of degree less than $`t`$, forcing $`t>d`$. For small $`h`$ the claimed lower bound in (6) is below $`e^{2w}`$, and $`g=n+1`$ would give $`h=\ln2`$. [Observed-atom inverse and the order test](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom) · [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401)

Consequently $`\lambda_g=o(h^A)`$ for every fixed $`A>0`$. One prescribed *entire ordered schedule* captures at least $`e^{-n\lambda_g}`$ of the collision probability. For $`0<\epsilon<1`$, outside conditional probability $`e^{-\epsilon E/2}`$, at least $`(1-\epsilon)n`$ time steps belong to excursions with $`t\ge g`$ and $`-\ln f_t/t\le (1+\epsilon)h/\epsilon`$. Indeed (5) gives $`R\le(1+\epsilon)E`$ there for large primes, and the cost of the parts exceeding the displayed rate bounds their total duration. The singleton rate $`\ln2`$ exceeds that threshold eventually. Here $`E\to\infty`$ because the first $`g-1`$ sites have distinct binary sums and adding independent digits cannot increase the peak atom.

The least span of any nonzero signed return agrees with $`g`$ whenever $`g\le n`$: trim its ends and then take an excursion between successive visits to zero. Thus (1) gives $`\ln W_\rho\ge(\ln2-o(1))(g-1)`$ when $`-\ln\rho=o(n)`$. In particular $`\ln\ln W_\rho\gg_{C,\kappa}h^{-1/3}\ln(2/h)`$ along every such slow sequence. For example, if a chronological graph of width at most $`n^A`$ for fixed $`A`$ catches half the bridge probability, then $`h\gg_{A,C,\kappa}(\ln\ln\ln n/\ln\ln n)^3`$ for all sufficiently large primes.

## One uninterrupted excursion at almost the original length

At an odd prime and any nonzero multiplier, two strict excursions can be joined with a one-site overlap:
```math
                        f_{a+b-1}\ge4 f_a f_b\qquad(a,b\ge2).              \tag{7}
```
Write the difference path as $`Z_{j+1}=xZ_j+D_{j+1}`$. Draw independently a strict length-$`a`$ and a strict length-$`b`$ excursion. The last digit of the first and the first digit of the second are each uniformly distributed on $`\{-1,1\}`$ by sign symmetry. Keep the half of these pairs for which the signs are opposite. Overlap the two digits, replacing their sum by zero. If the first excursion's last digit was $`d`$, the new state at the shared site is $`-d`$, exactly the first nonzero state of the second excursion. The concatenated path therefore first returns at $`a+b-1`$. The first $`a-1`$ digits force the deleted last digit because the first excursion ended at zero, and the other deleted digit is its negative. The map is injective at fixed $`a,b`$. The new digit has probability $`1/2`$ in place of two probabilities $`1/4`$, multiplying the weight of each retained pair by eight. This proves (7).

If $`E+n\lambda_g<n\ln2`$, there is a time $`2\le T\le n`$ with
```math
  n-T\le\frac{E+n\lambda_g}{\ln2},\qquad
  u_n e^{-n\lambda_g}\le 2^{-(n-T)}f_T\le u_n.                        \tag{8}
```
Choose a most likely ordered schedule from (5), of cost $`R\le E+n\lambda_g`$. It has $`S`$ singleton excursions and $`J\ge1`$ longer ones, since all singletons would cost $`n\ln2`$. Every part costs at least $`\ln2`$: a longer excursion must have a nonzero first digit. Remove the $`S`$ singletons and apply (7) to all the remaining lengths. The resulting length is $`T=n-S-J+1`$, and $`f_T\ge4^{J-1}2^S e^{-R}`$. Since $`(S+J)\ln2\le R`$, this gives the length bound and the lower probability in (8). For the upper bound, a strict excursion at the start followed by $`n-T`$ pairs of equal digits is an event inside the ordinary time-$`n`$ bridge and has exactly the indicated probability.

Thus at every slow high-order mark of (6), one fixed schedule consisting of one strict excursion and a prescribed equal-digit suffix retains conditional mass at least $`\exp[-o(E)]`$ at the original width. The suffix has length at most $`(1+o(1))E/\ln2=o(n)`$. In particular the unconditional first-meeting cost at this same multiplier satisfies $`-\ln f_T/T\le(1+o(1))h`$.
