# Consecutive sums in automatic sets

Erdős worker b20, December 1, 2026. Partial result for [Erdős #839](https://www.erdosproblems.com/839).

**Theorem.** Let $`A`$ be a set of positive integers recognized by a finite automaton in an integer base. If $`A`$ has positive upper natural density, there are fixed offsets $`b_i<\cdots<b_j`$, with $`i<j`$, such that for a positive lower natural density of starts $`n`$ the members of $`A`$ in $`[n+b_i,n+b_j]`$ are exactly these translated offsets and their sum belongs to $`A`$.

Consequently any automatic sequence of integers avoiding the forbidden configuration has upper natural density zero and therefore logarithmic density zero. The same configuration survives in any set differing from a positive-upper-density automatic set on a set of upper logarithmic density zero: the finite local window and the affine target allow the [fixed-window stability argument](digit-sums.md). The unrestricted conjecture remains open.

**Sparsity corollary.** Every automatic set avoiding the configuration has a convergent sum of reciprocals. The proof below needs only that some accepted word has minimum image size. If the configuration is absent, fix any positive-length minimum-rank word of length $`w`$ in the grouped base $`B`$. No accepted padded word may contain it. Among strings of length $`t`$, at most $`B^t(1-B^{-w})^{\lfloor t/w\rfloor}`$ avoid it, by testing disjoint blocks. Summing reciprocal weights over the shells from $`B^{t-1}`$ to $`B^t`$ now gives a convergent geometric series.

## Reading digits with padding

Use a deterministic automaton reading from the most significant digit. We may take its initial state to ignore leading zeros, by adding an initial state if necessary. Group digits in blocks of length $`l`$ such that the $`l`$th power of the zero transition is idempotent. Such an $`l`$ exists for every transformation of a finite set. Use the resulting base $`B`$. The transformation of its zero digit is denoted $`Z`$, so $`Z^2=Z`$. For a positive integer $`n`$ let $`f(n)`$ be the transformation of its canonical word in base $`B`$, and use the identity for the empty word representing zero. Write $`F(n)=Zf(n)Z`$. Products of transformations act in reading order, and $`D_d`$ is the action of the single digit $`d`$. In particular $`D_0=Z`$.

Let $`M`$ be the finite transformation monoid of all words, and let $`I`$ be the set of transformations with minimum image size $`r`$. Multiplying a member of $`I`$ on either side by any member of $`M`$ keeps it in $`I`$. For $`x,y\in I`$, the image of $`xy`$ is the image of $`y`$, and $`y`$ is injective on the image of $`x`$.

Some minimum-rank action takes the initial state to an accepting state. Indeed, fix a word of positive length with minimum rank. The proportion of length-$`t`$ digit strings omitting this word tends to zero, by checking disjoint intervals of the word length. This gives a bound at each power of $`B`$ and hence at all cutoffs, by bounding a cutoff by the next power. Padding on the left leaves the initial state fixed. Thus if no minimum-rank word were accepted, $`A`$ would have upper density zero.

Choose an accepted minimum-rank action $`m_0`$ and put $`m=Zm_0`$. Take an idempotent power $`e`$ of $`mZ`$. Then $`Ze=eZ=e`$ and $`em=m`$. For the last identity, $`m`$, $`mZ`$ and its positive powers have the same kernel partition: every subsequent transition in these products is injective on the current minimum-size image. An idempotent sends each point to a representative of its own kernel class. The monoid $`U=eMe`$ is a group with identity $`e`$. Its elements first apply $`e`$ and then permute the image of $`e`$, so they form a finite submonoid of its permutation group. In particular $`|U|`$ divides the factorial of the number of states.

The values $`F(n)`$ fill $`ZMZ`$ (including $`F(0)=Z`$). Initial or terminal zero padding is absorbed by $`Z`$. Inserting at least one whole zero digit between two canonical words multiplies their padded actions. The same holds simultaneously for $`F(n),F(kn)`$ for any fixed integer $`k`$ if the chosen width leaves a zero separator in both inputs. For example, the pairs for $`u`$ and $`v`$ in high-to-low order concatenate at $`uB^d+v`$ when $`B^{d-1}>\max(v,kv)`$. These identities also hold for a zero input with its external padding.

There exists a positive representative with $`F(n)=e`$, even if the first representative found is zero. Sandwich the digit one between two separated representatives of $`e`$. The resulting positive integer has padded action in $`U`$. Concatenating sufficiently many separated copies gives a positive representative of $`e`$.

## Choosing the summands

The offsets to copy are the positive integers $`b_1<b_2<\cdots`$ for which $`ef(b_i)`$ takes the initial state to acceptance. Fix a positive-length digit word $`W`$ of action $`m`$ and length $`s`$; leading zero digits in this word are allowed. Such a word exists by the definition $`m=Zm_0`$.

A positive lower density of integers are such offsets ending with $`W`$. For each high prefix $`z`$, append a separated representative of the correction $`(eF(z)e)^{-1}\in U`$, followed, after a zero separator, by $`W`$. There are finitely many corrections, so common fixed widths suffice for both separators. Starting with $`e`$, the resulting action is

```math
 eF(z)(eF(z)e)^{-1}m=m.
```

There is thus a good offset in each aligned interval of a fixed length. The indices of these offsets in the list $`(b_i)`$ have positive upper density as well, since there are at most $`X`$ indices up to value $`X`$.

Fix a positive integer $`v_0`$ with $`F(v_0)=e`$. Write $`V_0`$ for its canonical word. For later use, prescribe the leading word $`V_0\,0`$ and the trailing word $`0\,V_0`$. Both have the same length $`h`$. An integer $`z`$ with these disjoint ends satisfies $`F(z)\in U`$.

Take $`L`$ divisible by $`B^{\max(s,h)}`$, $`B-1`$, and the factorial of the number of states. Color each good index $`i`$ by $`i\bmod L`$ and $`\sum_{t<i}b_t\bmod L`$. Some color class $`T`$ has positive upper density. Its difference set has bounded gaps: a pairwise disjoint family of translates of $`T`$ has size at most the reciprocal of that upper density, by counting along cutoffs realizing it. A finite maximal such family has translation parameters whose translates of $`T-T`$ cover the integers.

We can therefore choose equal-colored $`i<j`$ with $`k=j-i+1=B^p+O(1)`$ for arbitrarily large $`p`$. Fix one sufficiently large for the leading-word test below and with $`k>B^2`$. We have $`k\equiv1\pmod L`$. The block sum $`C=\sum_{t=i}^j b_t`$ satisfies $`C\equiv b_j\pmod L`$. Thus both integers end in $`W`$ (choose $`j`$ large enough for this) and are congruent modulo $`B-1`$.

## Correcting the actions at two scales

For this fixed $`k`$ the pairs $`(F(t),F(kt))`$ form a monoid $`J`$ by separated concatenation, with identity $`(Z,Z)`$. The pair $`(e,e)`$ belongs to $`J`$. In fact a positive lower density of prefixes $`z`$ have the prescribed leading and trailing words simultaneously for $`z`$ and $`kz`$. To see this, restrict $`z`$ to any closed interval of positive relative length strictly inside the interval specifying $`V_0\,0`$ at each sufficiently large digit length. For $`k/B^p`$ close enough to one, $`kz`$ also starts with this word. Impose the trailing word by a single residue class modulo $`B^h`$, which $`k\equiv1\pmod{B^h}`$ preserves. Counting that progression in each interior interval, and using the geometric spacing of the scales, gives positive lower density. For every such prefix the pair lies in $`U\times U`$. Taking a common power of the pair gives $`(e,e)`$.

Every $`u\in U`$ is attained as $`F(t)`$ in every residue class of $`t`$ modulo $`k`$. To prove this, form the monoid of pairs $`(F(t),t\bmod k)`$, concatenating with a shift divisible by the order of $`B`$ modulo $`k`$ and long enough for a zero separator. It contains $`(e,0)`$ by taking the $`k`$th power of a positive representative of $`e`$. Sandwich it on both sides by $`(e,0)`$. This produces a subgroup of $`U\times\mathbb Z/k\mathbb Z`$ projecting onto both factors: $`F`$ fills $`ZMZ`$ and $`e(ZMZ)e=U`$, and every numerical residue is available before sandwiching. Since the orders of the factors are relatively prime, Lagrange's theorem gives the full product. Representatives with action $`e`$ and prescribed residue can always be taken positive by adjoining the positive representative for $`(e,0)`$.

Sandwich $`J`$ by $`(e,e)`$ to obtain a subgroup $`J_e`$ of $`U\times U`$. It projects onto both factors. In the second coordinate realize the desired action at a multiple of $`k`$ using the preceding paragraph. Consequently $`K=\{y:(e,y)\in J_e\}`$ is normal in $`U`$.

## A carry relation with arbitrary surrounding words

On the full monoid $`M`$ define $`x\sim y`$ when for every $`P,Q\in M`$ the group elements $`eP x Qe`$ and $`eP y Qe`$ agree modulo $`K`$. This is a two-sided monoid congruence because its contexts $`P,Q`$ are arbitrary.

We prove the following relation. Write $`a+d=cB+r'`$ with $`0\le a<B`$, $`1\le d<B`$, and let $`0\le u<B`$ satisfy $`u+c<B`$. Then

```math
 D_u D_a Z D_d \ \sim\ D_{u+c}D_{r'} .
```

Fix contexts $`P,Q`$. For the high context choose a fixed word of action $`P`$, length $`l`$, and numerical value $`A_P`$. Use
```math
 V=tB^{l+1}+A_P .
```
Choose positive $`t`$ with $`F(t)=e`$ in the residue class making $`B^2 V+uB+a`$ divisible by $`k`$. This is possible since $`B`$ is invertible modulo $`k`$. The zero separator ensures $`Zf(V)=eP`$. Put $`v=(B^2 V+uB+a)/k`$.

For the low context choose a fixed word of action $`Q`$, length $`l'`$, and numerical value $`A_Q`$. Choose positive $`t'`$ with $`F(t')=e`$ in the residue class satisfying
```math
 d B^{l'} + A_Q + B t'\equiv0\pmod k .
```
Take a sufficiently large multiple $`H'`$ of the order of $`B`$ modulo $`k`$ and set
```math
 H=l'+H',\qquad q=A_Q B^{H'}+B t',\qquad w=(dB^H+q)/k .
```
In exactly $`H`$ padded digits, $`q`$ consists of the $`Q`$-word, a nonempty string of zeros, the canonical word of $`t'`$, and a trailing zero. Its action followed by $`Z`$ is $`Qe`$. Also $`q<B^H`$, $`w`$ is integral, and $`0<w<B^{H-1}`$ since $`k>B^2`$.

Compare the integers $`w+vB^H`$ and $`w+vB^{H+2}`$. Their padded actions coincide: both have at least one zero separating $`v`$ from $`w`$, and $`Z`$ is idempotent. After multiplying by $`k`$, the separated word has digits consisting of $`V`$, then $`u,a,0,d`$, then the $`H`$ digits of $`q`$. In the overlapping word the middle string becomes $`u+c,r'`$, with the carry stopping there. Thus the two second coordinates in $`J`$ are precisely the two sides of the proposed relation surrounded by $`eP`$ and $`Qe`$. Sandwich the paired actions by $`(e,e)`$ and divide in $`J_e`$. Their first coordinates cancel, so the second coordinates agree modulo $`K`$, as required.

First set $`a=0`$ in the relation. It gives $`D_u Z D_d\sim D_u D_d`$ for all digits $`u,d`$, since $`Z^2=Z`$; for $`d=0`$ this last identity follows from idempotence alone. Thus an inserted zero between two digits can be erased in the quotient. Now put $`E_d=Z D_d Z`$ and work with these padded actions in the quotient. They generate a monoid with identity $`E_0=Z`$. Setting $`u=0`$ in the carry relation and sandwiching by $`Z`$ gives
```math
 E_a E_d\sim E_c E_{r'} .
```
Here a zero between $`D_c,D_{r'}`$ can be inserted by the preceding erasure law. For $`d=0`$ the padded relation is automatic. The relations without carry first give $`E_d\sim E_1^d`$ for positive digits; the single carry from $`B-1`$ and one then gives $`E_1^B\sim E_1`$. For every positive $`n`$, inserting zeros between its successive digits shows $`F(n)\sim E_1^{s_B(n)}`$, where $`s_B(n)`$ is its positive digit sum. Positive powers of $`E_1`$ with exponents congruent modulo $`B-1`$ agree. This uses no cancellation in the quotient monoid. It follows that $`F(C)\sim F(b_j)`$.

## Producing the forbidden sum

Set $`X=e f(C)`$ and $`Y=e f(b_j)`$. By taking identity contexts in the last equivalence, $`Xe=eF(C)e`$ and $`Ye=eF(b_j)e`$ agree modulo $`K`$. Thus $`\gamma=(Ye)(Xe)^{-1}\in K`$. Both $`X`$ and $`Y`$ have the image of $`m`$, since both words end in the fixed $`m`$-word. The same is true of $`\gamma X`$. Now $`\gamma Xe=Ye`$ implies $`\gamma X=Y`$, since $`e`$ is injective on this minimum-size image.

There is a positive lower density of integers $`t`$ attaining $`(F(t),F(kt))=(e,\gamma)`$. For each of the positive lower density of prefixes $`z`$ constructed above, the pair $`(F(z),F(kz))`$ is in $`J_e`$ since it already lies in $`U\times U`$. On its right attach a representative of its inverse times $`(e,\gamma)`$. Choose a common width leaving at least one separating zero digit in both outputs for all finitely many corrections. This gives distinct $`t`$ and preserves a positive lower density.

Finally translate the summands $`b_i,\ldots,b_j`$ by $`tB^D`$, choosing $`B^{D-1}>\max(b_j,C)`$. The initial state ignores the external left padding $`Z`$. Thus membership at each offset in the full window agrees with that computed from $`e`$, and the target has action from the initial state equal to that of $`\gamma f(C)=\gamma X=Y`$. It is accepted and exceeds every summand. This proves the theorem.
