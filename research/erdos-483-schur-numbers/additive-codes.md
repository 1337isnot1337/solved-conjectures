# Which zero-error codes transfer to Schur colourings?

Let $\Lambda=\lim_k S(k)^{1/k}$ in the extended reals. For a finite abelian group $A$ and a nonempty symmetric sum-free $`D\subset A\setminus\{0\}`$, form a graph $G$ on $A$ by joining distinct $x,y$ when $x-y\notin D$. Its independence number is exactly two. Three mutually distinguishable letters would have differences $x-y,y-z,x-z$ in $D$, a Schur triple.

A length-$`m`$ code is a set $X\subseteq A^m$ such that every two different words have a coordinate difference in $D$. Its rate in this note is $|X|^{1/m}$. The supremum of the rates is the ordinary Shannon capacity $\Theta(G)$. Restricting $X$ to additive subgroups defines $\Theta_{\rm add}(G)$. On a prime cyclic alphabet additive codes are precisely linear codes over the prime field. On a vector alphabet the additive requirement uses the prime field as scalars.

**Three conclusions.** The supremum of the additive capacities of these graphs is exactly $\Lambda$. On a sequence of prime cyclic alphabets there are nevertheless graphs of this kind whose ordinary capacities tend to infinity and whose additive capacities tend to one. On binary vector alphabets, ordinary codes with controlled growth under addition do give an interval transfer, with a quantitative loss proved below.

## Exact relation with the interval problem

If $L\le A^m$ is a code, give each nonzero word its first coordinate index with value in $D$. This is a sum-free $m$-colouring, since any monochromatic triple would give a triple in $D$ in that coordinate. The [finite abelian transfer](finite-abelian-transfer.md) gives $|L|^{1/m}\le\Lambda$.

For the converse, take an interval colouring on $[1,S(k)]$ and use the symmetric cyclic colouring on $B=C_{3S(k)+2}$ from the same transfer. Let $D_1,\ldots,D_r$ be its nonempty symmetric sum-free classes, with $r\le k+1$. In $A=B^r$, write $e_i x$ for the vector supported at coordinate $i$ with that entry $x$. Put

```math
 D=\bigcup_{i=1}^r e_iD_i .
```

The set is symmetric and sum-free. Two terms on separate axes have two nonzero coordinates in their sum. A triple on one axis would contradict the corresponding class colouring. The length-$`r`$ subgroup code consisting of the words $(e_1x,\ldots,e_rx)$ for $x\in B$ has $|B|$ elements and distinguishes every nonzero difference. Its rate is at least $|B|^{1/(k+1)}$. Taking a supremum over $k$ proves the equality.

## An unconditional separation on prime alphabets

Take a triangle-free $k$-edge-colouring of $K_n$ with $n^{1/k}\to\infty$, available from the superexponential multicolour triangle Ramsey construction. Make a graph $H$ on $v=kn$ vertices from $k$ disjoint labelled copies of the vertex set. In copy $i$ retain precisely the edges of colour $i$. Thus $H$ is triangle-free and contains edges. [OpenAI manuscript, Chapter 9, Theorem 1.1](https://cdn.openai.com/pdf/ten-proofs-oai.pdf#page=234)

Label the vertices by integers $u_j=j+bj^2+b^2j^3$ for $1\le j\le v$ and $b=3v^2+1$. Equality of two three-term sums of labels forces equality of the multisets, as shown by reading the power sums in the [distance-graph proof](README.md). Choose a prime $v^8<p<2v^8$ for sufficiently large $v$, so $p>3u_v$. Let $D\subset\mathbb F_p$ consist of both signs of the edge differences of $H$.

Then $D$ is sum-free. A putative triple modulo $p$ lifts to an equality of two three-label sums over the integers. Multiset equality forces the three oriented edges to balance at every vertex. A balanced three-edge multigraph without loops must be a directed triangle, excluded in $H$. In particular $0\notin D$. For the resulting prime cyclic graph $G$, use the word for vertex $x\in K_n$ consisting of its $k$ copy labels. Two distinct words have a distinguishing coordinate given by their edge colour. Hence $\Theta(G)\ge n^{1/k}$.

On the same graph, $\log\Theta_{\rm add}(G)\le |D|\log p/(p-1)$. This is the prime-field case of the known linear-capacity bound. For completeness, parameterize an additive length-$`m`$ code of dimension $a$ by its coordinate linear forms $\ell_1,\ldots,\ell_m$ on $\mathbb F_p^a$. The polynomial

```math
 P(z)=\prod_{j=1}^m\prod_{u\in D}(\ell_j(z)-u)
```

is nonzero at zero and vanishes elsewhere. Reducing modulo $z_i^p-z_i$ never increases total degree. The unique reduced polynomial for this function is $P(0)\prod_i(1-z_i^{p-1})$; uniqueness follows by univariate interpolation in each coordinate. Thus $a(p-1)\le m|D|$. Here $|D|\le v^2$, so $\log\Theta_{\rm add}(G)=O(p^{-3/4}\log p)$. This proves the separation with independence number fixed at two. Even optimizing over **all** additive codes on these particular alphabets loses the unbounded ordinary rate. [Guruswami and Riazanov, Theorem 1 and its antecedents](https://arxiv.org/abs/2009.05685)

## Extracting a linear code in characteristic two

Suppose the alphabet is a binary vector space and $X$ is an ordinary code of length $m$. All ambient powers are then binary vector spaces. For $X$ of size at least two put $Q=|6X|/|X|$, where $6X$ is the sixfold sumset. There is an additive subgroup code $L\subset X+X$ in the **same** graph power with

```math
 \dim_{\mathbb F_2} L \ \ge\ c Q^{-1}\log_2 |X|-O(1)
```

for an absolute $c>0$. Every nonzero element of $X+X$ has some distinguishing coordinate, so a subgroup there is indeed a code.

To prove the dimension estimate choose a random linear map $\pi$ to $\mathbb F_2^b$ with $b=\lceil\log_2 |6X|\rceil$. The expected number of nonzero elements of $6X$ in its kernel is $(|6X|-1)2^{-b}<1$. Choose a map missing all of them. Because a repeated pair sums to zero, $2X$ and $4X$ lie in $6X$. Therefore $\pi$ is injective on $X$ and on $X+X$. Its image $Y=\pi X$ has density at least $1/(2Q)$ in the target, and $b\ge\log_2|X|$. Sanders's subspace theorem gives a linear subspace $T\subseteq Y+Y$ of dimension at least $c Q^{-1} b-O(1)$. [Sanders, Theorem 1.5](https://doi.org/10.4064/aa146-1-6)

Lift each point of $T$ to its unique antecedent in $X+X$. If $t_1+t_2=t_3$ in $T$, the sum of their three lifts lies in $`6X\cap\ker\pi=\{0\}`$. The lift is thus linear and its image is the required $L$. This argument requires control on six-term sums to preserve the three-term relations between differences.

In particular if $|X+X|\le K|X|$, Plünnecke's inequality gives $Q\le K^6$. A family of binary ordinary codes with $(\log_2|X|)/(mK^6)\to\infty$ would therefore disprove #483. In the reverse direction additive codes themselves have $K=1$. The Ramsey construction cited above supplies high ordinary rates. Its sparse labelling supplies no small-doubling family with this rate, and the unrestricted Schur growth rate remains open. [Petridis, *New proofs of Plünnecke-type estimates for product sets in groups*](https://arxiv.org/abs/1101.3507)
