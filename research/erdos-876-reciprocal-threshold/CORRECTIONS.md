# Two correction terms after a fixed block of powers of two

OpenAI Codex and Cinna Davis, 27 December 2026

Fix $`d\ge2`$. A set of positive integers is admissible if no term is a sum of distinct smaller members plus a remainder in $`[0,d-1]`$, including the empty sum in this exclusion. As in [the limiting theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/PROOF.md), write $`R_d(N)`$ for the supremum of the reciprocal weight $`w(Y)=\sum_{y\in Y}1/y`$ over admissible sets with all terms at least $`N`$. For $`d`$ a power of two this is the problem left after taking all the powers of two below $`d`$ and requiring the next term to be at least $`N\gt d`$.

Let $`k`$ maximize $`\log(k+1)/(d-1+k)`$, $`q=d-1+k`$ and $`C_d=\log(k+1)/q`$. The maximizing index is unique. For $`d=2`$ we have $`k=2`$, and for $`d\ge3`$ we have $`k\ge3`$.

**Theorem.** For each fixed $`d\ge2`$,
```math
 R_d(N)=C_d+\frac{2}{(k+2)N}\bigl(\log N-\log\log N\bigr)
          +O_d(1/N).
 \tag{1}
```
If the minimum is required to be exactly $`N`$, the same formula holds for every $`N`$ when $`d=2`$, and along $`N\equiv0,1\pmod q`$ otherwise. For $`d\ge3`$ the other residue classes have a uniform gap below $`C_d`$ for sufficiently large $`N`$.

There is also a bounded-error description of the sets with weight at least $`R_d(N)-K/N`$, for any fixed $`K\ge0`$. Write $`M`$ for the actual minimum. The intersection with $`[M,(k+1)M)`$ differs in $`O_{d,K}(1)`$ positions from the model
```math
 \bigcup_{i=1}^k\{y\in[iM,(i+1)M):y\equiv1+i(M-1)\pmod q\}.
 \tag{2}
```
In fact $`M=N+O_{d,K}(N/\log N)`$.

The asymptotic expansion for $`d=1`$, without any prescribed block, appears in [*Two correction terms for the reciprocal sum of a sum-free sequence*](https://github.com/TenLights-Nanxiao/sum-free-reciprocals/blob/main/paper.typ). We use its translated layers for the lower bound and its reflection method for the upper bound. For $`d\ge2`$ we first need the structure of the residue classes, a charge for misplaced terms at the ends of intervals, and the resulting sharp coefficient in a packing bound.

## 1. A family of layers

Start with any $`M`$ in a permitted residue class. Take $`P`$ in (2) with the last $`d`$ positions of each interval discarded. The [verification of the model](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/STABILITY.md) in Section 5 works even for repeated summands when there are at least two of them. Indeed, if the target index is $`j`$, the $`s\ge2`$ indices of the summands total $`u`$, and $`v=j-u`$, a representation requires $`s\le u\le j`$ and $`0\le v\le s-1`$. With $`r=M\bmod q`$ the remainder then has residue $`1-s+v(r-1)`$, represented by an integer between $`1-k`$ and $`-1`$. When $`k=2`$ this uses $`v=0`$. A single summand with an allowed remainder can reach another model position only by equality, by spacing.

Put
```math
 b=\lfloor M/\log M\rfloor,\qquad
 U=\sum_{p\in P}p+(k+1)Mb+d,\qquad
 F=\bigcup_{j=0}^b (jU+P).
```
In a proposed representation of a term $`jU+p`$, the sum of the indices of the layers used is at most $`j`$. Thus at most $`b`$ terms from positive layers can occur. Those from layer zero use distinct members of $`P`$. The sum of all the model parts plus the allowed remainder is therefore below $`U`$. It must equal $`p`$, and the layer indices must total $`j`$. The only possibility would be the single term $`jU+p`$ itself. Hence $`F`$ is admissible.

We have
```math
 |P|=kM/q+O_d(1),\qquad
 U=\frac{k(k+2)}{2q}M^2+O_d(M^2/\log M).
```
The weight of layer zero is $`C_d+O_d(1/M)`$ by Riemann summation. For the rest,
```math
 \sum_{j=1}^b\sum_{p\in P}\frac{1}{jU+p}
 =\frac{|P|}{U}\sum_{j=1}^b\frac1j+O_d(M^2/U^2)
 =\frac{2}{(k+2)M}(\log M-\log\log M)+O_d(1/M).
```
One may take $`M`$ within $`q`$ of $`N`$, with $`M\ge N`$. This proves the lower bound. Finite sets extend indefinitely as in the limiting theorem.

## 2. The first block and its tail

It suffices to consider any sequence of admissible sets with actual minimum $`M\to\infty`$ and weight tending to $`C_d`$. The [stability theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/STABILITY.md) gives the permitted residues of $`M`$ and excludes all others, proving the asserted uniform gap by contradiction using the limiting upper bound.

Use the [endpoint estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/ENDPOINTS.md) with its fixed $`\eta`$ and $`J=q\lfloor\eta M/q\rfloor`$. Let $`A`$ consist of the terms below $`T=(k+1)M+J`$ and let $`h`$ count the symmetric difference between $`A`$ and the untrimmed model (2). Then $`h=o(M)`$ and
```math
 w(A)\le C_d+O_d(1/M)-\gamma_d h/M .
 \tag{3}
```
The [packing lemma](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/PACKING.md) gives
```math
 Q=\frac{k(k+2)}{2q} M^2+O_d(M(h+1)),\qquad
 W=\frac{kM}{q}+O_d(h+1).
```
The remaining terms $`Z=Y\setminus A`$ exceed $`Q`$ and every subset of diameter at most $`Q`$ has at most $`W`$ members. Moreover $`[T,Q]\subset\Sigma(A)+[0,d-1]`$. Thus no term of $`Z`$ is a sum of distinct smaller members of $`Z`$ plus a remainder in $`\{0\}\cup[T,Q]`$. This uses the disjointness of $`A`$ and $`Z`$.

The [harmonic range lemma](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/HARMONIC.md) with $`n=M`$ gives
```math
 w(Z)\le\frac WQ(\log M-\log\log M+O_d(1)),\qquad
 \frac WQ=\frac2{(k+2)M}+O_d\bigl((h+1)/M^2\bigr).
```
Since $`\log M/M\to0`$, the part of the error proportional to $`h`$ is absorbed by half the loss in (3). Consequently
```math
 w(Y)\le C_d+\frac{2}{k+2}\varphi(M)+O_d(1/M)
                    -\frac{\gamma_d h}{2M},\qquad
 \varphi(t)=\frac{\log t-\log\log t}{t}.
 \tag{4}
```

## 3. Passing to the supremum

Take sets of weight at least $`R_d(N)-K/N`$ with $`M\ge N`$. Their weights tend to $`C_d`$ by the limiting theorem. Since $`\varphi`$ decreases eventually, (4) yields the required upper bound in (1) by taking, for example, $`K=1`$. The same argument uses the lower construction at the prescribed minimum when that minimum is permitted. All estimates hold uniformly for large $`N`$ by applying the argument to any putative violating sequence.

Comparing (4) with the lower bound gives
```math
 \varphi(N)-\varphi(M)+h/M=O_{d,K}(1/N).
```
Both terms on the left are nonnegative for large $`N`$. We have $`M\lt2N`$ eventually since $`\varphi(N)-\varphi(2N)\sim(\log N)/(2N)`$. On $`[N,2N]`$ the magnitude of the derivative of $`\varphi`$ is bounded below by a positive constant times $`(\log N)/N^2`$. This gives the bound on $`M-N`$ and also $`h=O_{d,K}(1)`$, proving the stability assertion.

The large-$`N`$ result does not decide the unrestricted $`2.10`$ threshold of [Yang’s Problem 5.3](https://files.sciengine.com/pdfs/1674-7216/3NvsX74oSKhDF8fQo.pdf#page=19).
