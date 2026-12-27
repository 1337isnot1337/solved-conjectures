# A chain in an o-minimal expansion

Assume the hypothesis of the [coefficient prediction theorem](https://github.com/1337isnot1337/solved-conjectures/blob/53ef174e17aa7ba7a44de1a879724862d9422326/research/erdos-1154-subfields/gauge.md). Thus $`X\subseteq 2^\omega`$ has Hausdorff dimension one and $`|X|=\lambda`$, where $`\lambda`$ is the least size of a set of positive Hausdorff measure for the gauge $`g(2^{-m})=1/\log_2(m+2)`$.

**Theorem.** In any fixed countable-language o-minimal expansion $`\mathcal R`$ of the ordered real field there are proper subfields $`F_a`$, $`0\le a\le1`$, with $`F_0=\mathbb Q`$ and $`\dim_{\rm H} F_a=a`$. For $`a>0`$ the field $`F_a`$ is an elementary substructure of $`\mathcal R`$ of size $`\lambda`$ and

```math
 F_a=\bigcup_{0\le b\lt a} F_b .
```

Moreover $`\operatorname{trdeg}(F_b/F_a)=\lambda`$ for $`0\le a\lt b\le1`$, and $`\operatorname{trdeg}(\mathbb R/F_1)=\mathfrak c`$.

[Yi Yu](https://doi.org/10.5281/zenodo.24730994) proves the chain theorem under $`\operatorname{cov}(\mathcal M)=\mathfrak c`$. We use the same idea of reserving independent reals and taking definable closure. To use the prediction argument, one must control the effect of errors in the earlier parameters of a definable function. This is possible on a neighborhood of the actual tuple.

## Tuples of parameters

Write $`D(P)`$ for the set of reals uniquely specified by formulas with finitely many parameters from $`P`$. It is idempotent as a closure operation, by substitution of definitions. We have $`|D(P)|\le\max(\aleph_0,|P|)`$. It is an elementary substructure by the Tarski–Vaught test. In fact it is closed under the language operations, and every nonempty unary set definable over it either contains a rational point or is finite by o-minimality. In the latter case its elements are definable by their order.

Consider any sequence in which each term lies outside $`D`$ of all earlier terms. Every finite tuple of distinct terms avoids every parameter-free definable set of empty interior in the corresponding Euclidean space. To see this, take the terms in increasing order of their indices and argue by induction. If $`(p,u)`$ is in a parameter-free definable set $`S`$, its last coordinate cannot be a boundary point of the fiber $`S_p`$, since the finitely many boundary points are definable over $`p`$. So there are rationals $`r\lt u\lt v`$ with $`(r,v)\subseteq S_p`$. The parameter-free definable set

```math
 \{y:(r,v)\subseteq S_y\}
```

contains $`p`$, hence has nonempty interior by induction, starting with the empty tuple. Thus $`S`$ has nonempty interior. Permutation of coordinates preserves the assertion. In particular, no term is definable from any of the others together, since the graph of a function has empty interior.

Let $`f`$ be a total parameter-free definable real-valued function of a tuple $`(p,u)`$ as above with distinguished last variable. The locus where $`f`$ is $`C^1`$ on a neighborhood is parameter-free definable, using the limit definitions of derivatives. It is dense by [smooth cell decomposition, Theorem 1.1.24](https://escholarship.org/content/qt3046c8hr/qt3046c8hr_noSplash_24f7a7e2ed2fc31e4d23af0668c46fb1.pdf?t=mui1af#page=25), since the open cells have dense union. Consequently $`f`$ is $`C^1`$ on a neighborhood of this tuple. If the derivative in the last variable vanishes there at the tuple, then it vanishes on an interval about $`u`$ at fixed $`p`$, by the same finite boundary argument in that fiber. Constancy on this interval gives $`f(p,u)\in D(p)`$ by evaluation at a rational point. We have proved

```math
 f(p,u)\notin D(p)\quad\Longrightarrow\quad
 \partial_{\rm last} f(p,u)\ne0.
```

## Predicting the values

Use the digit construction and sets $`G`$ of the coefficient prediction theorem, now writing $`G_t`$ for the set with $`s=t`$. Enumerate in order type $`\lambda`$ all triples $`(t,B,x)`$ with rational $`0\lt t\lt 1`$, integer $`B>1/t`$ and $`x\in X`$. At each stage first choose a reserve in $`[0,1]`$ outside the definable closure of all previous terms, including earlier reserves. Then choose the generator $`u_{t,B,x}`$ as follows.

Let $`P`$ consist of all terms chosen so far, including the new reserve. This set and $`D(P)`$ have size below $`\lambda`$. Use exclusion codes for all points of $`D(P)\cap[0,1]`$. In the function codes, replace the degree by a natural number indexing a total parameter-free definable function $`f`$ of finitely many variables with the last distinguished. Interleave the binary expansions of the parameters $`p`$ from $`P`$ in the other variables. An empty parameter list uses a constant zero tail. Include every such pair $`(f,p)`$ with distinct parameters. There are fewer than $`\lambda`$ codes in total, by countability of the language and finite arity.

Run the same block construction with the label $`x`$ and exponent $`t`$. The interval test for a predicted function now uses $`H(v)=f(p',v)`$ at the decoded tuple $`p'`$. Require the same grid inequality throughout the chosen subinterval, taking an arbitrary subinterval if necessary. The exclusion steps guarantee $`u=u_{t,B,x}\notin D(P)`$ independently of all function tests.

If $`f(p,u)\notin D(p)`$, the tuple argument applies to $`(p,u)`$. On a small closed box about the tuple the first derivatives are bounded and the absolute last derivative is bounded below by a positive constant. On sufficiently late correct predictions, each coordinate error of $`p'`$ is at most $`2^{-2n}`$ at block depth $`n=B^j`$. The mean value theorem gives $`|f(p',v)-f(p,v)|\le C2^{-2n}`$ uniformly on the current interval, with the absolute derivative of $`H`$ bounded above and away from zero there. The grid argument therefore gives $`f(p,u)\in G_t`$. This holds simultaneously for every coded pair satisfying the condition.

## The subfields

For $`a>0`$ take $`F_a=D(\{u_{t,B,x}:t\lt a\})`$. The generators for each rational $`t\lt a`$ have dimension at least $`t`$ by the unchanged digit count as $`B`$ tends to infinity. This gives the lower bound $`a`$. For the upper bound, take a value in $`F_a\setminus D(\varnothing)`$ and an inclusion-minimal finite set of its defining generators. Write it as $`f(p,u)`$ with $`u`$ the last of them chosen, making the defining function total by using zero where the formula fails to define a unique value. By minimality it is outside $`D(p)`$. Hence

```math
 F_a\subseteq D(\varnothing)\cup
 \bigcup_{t\in\mathbb Q\cap(0,a)} G_t .
```

The right hand side has dimension at most $`a`$ by countability. Finite parameter lists give left continuity, and each nonzero level has size $`\lambda`$.

Finally every algebraic real over a subfield is definable from its polynomial coefficients and its order among the real roots. Thus independence from all the other terms gives algebraic independence of the generators with labels in $`(a,b)`$ over $`F_a`$, and of all reserves over $`F_1`$. The first family has size $`\lambda`$, as does the second. If $`\lambda\lt\mathfrak c`$, then $`\operatorname{trdeg}(\mathbb R/F_1)=\mathfrak c`$ also follows by counting finite expressions and their algebraic extensions. This proves strictness and properness.
