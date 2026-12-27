# Reciprocal sums after a block of powers of two

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

[Yang’s Problem 5.3](https://files.sciengine.com/pdfs/1674-7216/3NvsX74oSKhDF8fQo.pdf#page=19) asks whether a sequence of distinct increasing positive integers can have reciprocal sum greater than $`2.10`$ if no term is a sum of distinct earlier terms. It is part of [Erdős problem 876](https://www.erdosproblems.com/876). The [original question](https://users.renyi.hu/~p_erdos/1977-27.pdf#page=10) asks for the full maximum.

**Partial result.** Fix the initial terms $`1,2,\ldots,2^{r-1}`$ consisting of the first $`r\ge1`$ powers of two. How much reciprocal weight can a continuation add if the next term must be at least $`N`$? Write $`d=2^r`$ and let $`R_d(N)`$ be the supremum of the added weight. Choose the unique positive integer $`k`$ maximizing $`\log(k+1)/(d-1+k)`$ and put $`q=d-1+k`$. For fixed $`d`$ we obtain
```math
 R_d(N)=\frac{\log(k+1)}q+
 \frac{2}{(k+2)N}\bigl(\log N-\log\log N\bigr)+O_d(1/N).
```
The whole sum includes another $`2-2/d`$. Its limiting supremum is always below $`2.01`$. For instance, after the single term 1 we have $`q=3`$ and $`k=2`$. One can approach the limiting tail weight $`\log(3)/3`$ with a progression of step 3 between $`N`$ and $`3N`$. Suitable translates of the progression give both correction terms.

The statements apply more generally to every integer $`d\ge2`$ if one forbids representations of a tail term by distinct earlier tail terms plus a remainder between 0 and $`d-1`$, allowing the empty sum. For powers of two these are exactly the remainders supplied by the fixed terms.

**Structure.** Let $`K`$ be fixed. Every tail within $`K/N`$ of the supremum has minimum $`M=N+O_{d,K}(N/\log N)`$. In the interval $`[M,(k+1)M)`$ it differs in only $`O_{d,K}(1)`$ positions from
```math
 \bigcup_{i=1}^{k}\{y\in[iM,(i+1)M):y\equiv 1+i(M-1)\pmod q\}.
```
For $`d\ge3`$, only $`M\equiv0,1\pmod q`$ are possible for large $`N`$. For $`d=2`$ all three classes are possible. The expansion above holds with $`M=N`$ prescribed in any of the permitted classes. In every other class there is a fixed gap below the limiting value.

**The third term.** The [sharper expansion](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/SHARP.md) gives an explicit coefficient for the error above. Put $`m=\lceil k/2\rceil`$, $`c=k(k+2)/(2q)`$ and $`H_m=\sum_{i=1}^m1/i`$. The error $`O_d(1/N)`$ in the formula for $`R_d(N)`$ equals
```math
 \frac1N\left[
 \frac{k}2+\frac{k}{2(k+1)}+\frac{d-1}{q(k+1)}
 +\frac{2}{k+2}\left(\log\frac{cm}{k+1}+\gamma-1-\frac{k+1}{k}(H_m-1)\right)
 \right]+o(1/N),
```
where $`\gamma`$ is Euler’s constant. Prescribing the minimum gives [different coefficients](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/PRICES.md) in the other permitted classes.

Every continuation within $`o(1/N)`$ of $`R_d(N)`$ must have $`M\equiv1\pmod q`$ for large $`N`$. Its first terms are **exactly** the progression of step $`q`$ from $`M`$ up to but excluding $`(k+1)M+d-1+q\binom{k+1}2`$. The next groups have [specified limiting sizes](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/PROFILE.md) at the multiples of $`cM^2`$. For example, after 1 and 2 we have $`d=4`$, $`k=3`$ and $`q=6`$. Near $`5M^2/4`$ the group has $`M/6+o(M)`$ terms. At each fixed subsequent multiple it has $`M/2+o(M)`$.

**Growing initial block.** There is a [separate uniform formula](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/GROWING.md) as $`d`$ grows, valid for every $`N\ge d`$ with an absolute error bound,
```math
 dR_d(N)=\log\frac d{\log d}+
       \log\left(1+\frac{d^2}{N\log d}\right)+O(1).
```
The [sharper theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/UNIFORM.md) reduces the supremum to a finite comparison with error $`o(1/d)`$, uniformly for every $`N\ge d`$. One need only consider progressions of step $`d+k-1`$ for $`1\le k\le d`$ and, for each step, at most two starting indices. For one of these choices the first term can be moved up to $`N`$ while shortening the progression.

The [explicit formulas](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/TRANSITION.md) describe the changes in this approximation as $`N`$ grows. For example, put $`K=d/\log d`$. If $`(N-d)/K\to 2.2`$, moving only the first term improves on **every** ordinary arithmetic progression, by at least a positive constant times $`1/d`$ for large $`d`$.

If $`d`$ is the first omitted power of two, the supremum of the **whole** sum is
```math
 2+\frac{2\log d-2\log\log d+\gamma-\log 2-4+o(1)}d .
```
[Near equality](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/RANKS.md) to within $`o(1/d)`$ forces the term of every fixed rank $`i`$ after the powers to be $`i(d+K)+o(K)`$. For every fixed $`0\lt\delta\lt1/2`$, all ranks up to $`(1/2-\delta)K^2`$ are present, with terms asymptotic to $`id`$ uniformly. The reciprocal weight beyond $`(1/2+\delta)dK^2`$ is $`o(1/d)`$.

The [replacement argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/REPLACEMENTS.md) finds two subset sums separated by at least a constant times $`d/\log d`$ but less than $`d`$. To get this much separation at small cost, it replaces groups of terms by nearby single terms. Every successful replacement decreases the sum by at least one. A comparison of gaps early and late in the sequence then gives the upper bound. This part uses the sparse bound from the limiting theorem and can be read independently of the fixed-$`d`$ classification.

## After an arbitrary fixed prefix

Let $`P`$ be any finite admissible set, let $`B`$ consist of its subset sums, including zero, and suppose that the next term must exceed $`N`$. As $`N`$ tends to infinity, the supremum of the weight that can be added to $`P`$ tends to a computable number $`H_B`$. There is an [interval formula](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/ESCAPE.md) for this number. Choose a modulus $`q`$ and a finite union of bounded open intervals $`U_r`$ for each residue. For points $`x_j\in U_{r_j}`$, require that
```math
 \sum_j x_j\notin U_{b+\sum_j r_j}\qquad(b\in B)
```
for any positive number of summands, except one summand with $`b=0`$. Repetitions are allowed. Then
```math
 H_B=\sup_{q,U}\frac1q\sum_r\int_{U_r}\frac{dx}{x}
```
with rational endpoints at least one. An [explicit bound on the endpoints](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/WINDOW.md) depends only on the sum of $`P`$, after rescaling to start at one.

The [proof and approximation procedure](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/SPECTRUM.md) use the largest Fourier coefficients to forbid sums of two or more terms. A binary sequence recorded at the same time keeps track of which individual differences are forbidden by $`P`$. Enumerating interval patterns supplies lower bounds. A compactness argument gives a terminating search for strict upper bounds. The procedure need not be efficient.

Every fixed positive pattern can be beaten by a legal continuation consisting of a discretization and several translated copies. Hence if no admissible set attains the full supremum in [Levine and O’Sullivan’s question](https://matwbn.icm.edu.pl/ksiazki/aa/aa34/aa3412.pdf#page=9), a maximizing sequence has a subsequence converging on each finite interval to a finite prefix $`P`$ for which approaching $`H_B`$ requires unbounded periods or unbounded numbers of intervals.

The [extension to measurable probabilities](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/REGULAR.md) gives another necessary condition in this case. For any maximizing description in terms of residues and a finite-dimensional torus, the probabilities of the local binary words must vary by at least a constant times $`t\log(1/t)`$ in integrated absolute difference under some translations of size at most $`t`$, for every sufficiently small $`t`$. This rules out probabilities with an integrated translation bound of order $`t`$. It does not guarantee the existence of a maximizing description with that bound.

## Prefixes whose subset sums fill a central interval

Suppose $`B`$ contains every integer from $`D`$ through $`S-D`$, where $`S=\max B`$ and $`1\le D\le S/3`$. Let $`k`$ be the largest size of a subset of $`\{0,\ldots,D-1\}`$ with no positive difference in $`B`$. The [central interval estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/CENTRAL.md) compares the limiting weight $`H_B`$ to the supremum $`R_B(S+1)`$ when the next term can be any integer above $`S`$. For example, if $`\log D=o(\log S)`$, then
```math
 H_B\sim k\frac{\log S}{S},\qquad R_B(S+1)\sim2 k\frac{\log S}{S}.
```
A [construction with varying group sizes](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/WIDTH.md) shows that $`R_B(S+1)>H_B`$ eventually when $`D=S^{\beta+o(1)}`$, $`k=S^{\eta+o(1)}`$, $`\beta\lt1`$ and $`(1-\beta)^2>\eta(1-\eta)`$. Thus in these families a sufficiently large prefix cannot be the finite limit of a maximizing sequence that loses weight at infinity.

There is a sharper [formula for two missing remainders](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/HOLES.md). Suppose the only missing integers in $`[0,S]`$ are $`g,S-g`$, for fixed $`g\ge1`$. Then
```math
 S H_B=2\log S-2\log\log S-2-\log\big((g+1)(2g+1)\big)+o(1).
```
The construction uses two residue classes with different left endpoints. If the first active time in a pattern is normalized to have infimum 1, the first time at which two sites at distance $`g`$ are available must approach $`(2g+1)/(g+1)`$ for sufficiently close approximations. Taking $`g=4`$ gives examples starting with $`1,2,5,9`$ and repeatedly appending the current sum minus four.

## When only the first term is prescribed

Let $`R(n)`$ denote the supremum when the least term is $`n`$ and there is no prescribed earlier block. A [separate argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/THIRD.md) gives the constant term at scale $`1/n`$,
```math
 R(n)=\log 2+\frac{3}{4n}
    +\frac{2}{3n}\left(\log n-\log\log n+\gamma-1+\log\frac34\right)
    +o(1/n),
```
where $`\gamma`$ is Euler’s constant. The formula also holds with least term at least $`n`$. For least term exactly $`n`$, every set within $`o(1/n)`$ of the supremum contains all integers from $`n`$ to $`2n`$ inclusive once $`n`$ is sufficiently large.

This refines the [two logarithmic correction terms and bounded-hole estimate](https://github.com/TenLights-Nanxiao/sum-free-reciprocals/blob/4aa3f490c6a16ff2c79a44d4499ffa2f68de6e4b/paper.typ) in the earlier preprint. It is partial progress on [Yang's Problem 5.2](https://files.sciengine.com/pdfs/1674-7216/3NvsX74oSKhDF8fQo.pdf#page=19). The exact supremum for a prescribed first term is still unknown in general.

## Reading the proof for a fixed block

Start with [the two logarithmic terms and their construction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/CORRECTIONS.md). Its five ingredients are as follows.

1. [The sharp limit](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/PROOF.md) comes from translating neighborhoods at distances in the limiting support. A coupling accounts for different reciprocal weights in successive unit intervals.
2. [Stability](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/STABILITY.md) recovers the residue classes from equality in the limit. It excludes even isolated terms of the wrong class away from the interval endpoints.
3. [The endpoint estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/ENDPOINTS.md) pairs misplaced terms with holes and bounds the net loss of reciprocal weight.
4. [The packing lemma](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/PACKING.md) finds a long interval of subset sums with remainders and controls how many later terms fit in an interval of that length.
5. [The harmonic estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/HARMONIC.md) uses pairs and reflection to find a second long interval. It bounds how long the later terms can retain a high density.

For the next coefficient, [the endpoint calculation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/PRICES.md) accounts for each extra or missing term in the first progression. [The layer bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/PROFILE.md) extends the argument for a prescribed first term to several residue classes and optimizes the first groups after the progression. [The final proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/SHARP.md) gives a matching construction and recovers every term of the first progression.

The [source and review record](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/AUDIT.md) explains which arguments build on existing work for sequences without a prescribed prefix. [The research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3476) tracks the unrestricted question.

**Scope.** The fixed-$`d`$ expansion gives no explicit cutoff for $`N`$. The uniform approximation has no explicit error for small $`d`$. The results on arbitrary prefixes give a limiting formula and rule out loss of weight for certain families. These results leave the numerical bound open for small omitted powers and small next terms. Yang’s threshold and the full maximum remain open in the sources checked.

**Lean status.** Not formalized. Independent internal readers checked all twenty-two arguments. The audit records the scope of each reading.
