# A common index with unequal private alphabets

**Partial lower bound for [#1893](https://github.com/1337isnot1337/solved-conjectures/issues/1893).** Use the [generalized stars](README.md) of [Bucić, Draganić, Sudakov and Tran, Question 6.4](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=28). The construction works with any number of splits. Even with only two splits it can improve [formula (1)](small.md) by a polynomial factor for every fixed distance between them.

We use the [conditional support reduction](reduction.md) from [PR 1920](https://github.com/1337isnot1337/solved-conjectures/pull/1920). The use of common indices is related to the [six-uniform constructions](six.md#three-constructions) and their [archived source](https://github.com/1337isnot1337/solved-conjectures/blob/414f508ce259524957876fbee6b8f4e97c178e1a/research/c2-03-archive/NEXT.txt). Here a single index suffices. The private alphabet sizes vary with the identities of the coordinates.

## Construction

Assume $`n\ge 2r`$ and $`\prod_{i=1}^{r-1}d_i\lt n`$. Choose $`1\le b\lt r`$, put $`c=r-b`$ and require at least one split in $`[c,b]`$. Write $`D_h=\prod_{i=h}^b d_i`$. Then
```math
 \mathop{\mathrm{ex}}(n,St_r(d))\gg_r n^c D_c^b \prod_{i=1}^{c-1}d_i^{i-1}.
```

Mark $`b+1`$ coordinates and label them $`1,\ldots,b+1`$. Each carries the same index with $`\lfloor n/D_1\rfloor`$ possible values. In addition, label $`\ell`$ gets an independent private symbol with $`D_{\min(\ell,c)}`$ choices. The combined alphabet fits in $`[n]`$. Leave all other coordinates free. The tuple count is
```math
 n^{c-1}\lfloor n/D_1\rfloor\prod_{\ell=1}^{b+1}D_{\min(\ell,c)}
 \ \ge\ \tfrac12 n^c D_c^b\prod_{i=1}^{c-1} d_i^{i-1}.
```

In any ordering, let $`h`$ be the first position with a marked coordinate. Since only $`c-1`$ coordinates are free, $`h\le c`$. Take the first split $`i\ge h`$, which satisfies $`i\le b`$ and $`D_i=D_h`$. Conditioning through position $`i`$ fixes the common index.

There are $`b-h+2`$ marked labels $`\ell\ge h`$, each with at most $`D_h`$ private symbols. At most $`b-h+1`$ marked coordinates occur through position $`b`$. Thus at least one of these labels occupies a position $`j>b`$. Given the prefix through $`i`$, its support is at most $`D_i\le \prod_{t=i}^{j-1}d_t`$. This is an obstruction for every ordering, proving the lower bound by the reduction.

## Strict improvement over the polynomial formula

Suppose the only splits are $`a\lt b`$, with degrees $`A,B`$, and put
```math
 D=AB,\qquad g=b-a,\qquad s=\min(b+1,r-a),\qquad t=\min(a+1,g).
```
For $`a\lt c\le b`$ our new term is
```math
 T=n^c D^{a-1}B^{g+1}.
```
For $`(a,b,c)=(2,3,3)`$ this agrees with the three-pair term in [uniformity six](six.md). The comparison below is with $`F_r`$ from [formula (1)](small.md). It does not imply a matching upper bound.

In this two-split case, that formula reduces to
```math
 F_r=\max\{n^{r-s}D^s,\ n^b B^c,\ n^{r-a-1}D^{a+1-t}A^t\}.
```
Indeed, using the notation of that formula, a choice with $`k_r>0`$ is bounded by a suffix term $`n^aD^{r-a}`$ or $`n^bB^c`$, as in the [earlier simplification](small.md#simplifying-the-formula-in-uniformity-four). If $`k_r=0`$ then all $`q_u\le D`$, which suffices for $`p\ge b+1`$. Also $`p>a`$ since $`C_p>1`$. In the remaining range $`a\lt p\le b`$, we have $`C_b=A`$ and $`k_b\le\max(0,p-g)`$, since positive $`k_b`$ requires $`b-p+k_b\le a`$. Thus at least $`\min(p,g)`$ factors are at most $`A`$. The resulting upper bound
```math
 n^{r-p}D^p(A/D)^{\min(p,g)}
```
is largest at $`p=a+1`$. The first two terms of the maximum are attained by the prefix or suffix choices. For the third take $`p=a+1`$, $`k_j=\max(0,p+a-j)`$ through $`j=b`$ and $`k_j=0`$ afterwards.

Fix any integers $`g\ge1`$, $`0\le z\lt g`$, $`a\ge2+z(g+3)`$. Set $`b=a+g`$, $`c=b-z`$, $`r=b+c`$, $`q=g+2`$. For sufficiently large integers $`x`$ use
```math
 A=x,\qquad B=x^{gq},\qquad n=x^{1+(g+1)q}.
```
After division by $`n^r`$ the new term is $`x^{-bq-g-1}`$. The three old terms are
```math
 x^{-(b+1)q},\qquad x^{-c(q+1)},\qquad x^{-(a+1+tg)q}.
```
The first dominates since $`c(q+1)-(b+1)q=a-2-z(g+3)\ge0`$ and $`t\ge1`$. Hence **$`T=xF_r`$**. This includes adjacent splits and also arbitrarily large gaps. For a fixed gap, the uniformity can be arbitrarily large.

## Checks

Run `python3 common_index_check.py` from this directory with Python 3.10 or newer. The [finite checks](common_index_check.py) verify 919,364 orders of 288 constructions through uniformity seven, 1,008 comparisons with $`F_r`$ through uniformity eight and 72 examples of strict improvement. The proof is a written one.
