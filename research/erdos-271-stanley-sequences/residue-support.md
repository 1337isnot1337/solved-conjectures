# Recognizing modular sequences from their residues

Let $`S`$ be a Stanley sequence with first term zero. Use the [omitted set](blocks.md) $`H(S)`$ and its maximum $`h`$ with the convention $`h=-1`$ for the empty set. For $`b\ge2`$, let $`R`$ be the residues of **all** elements of $`S`$ modulo $`b`$. A residue $`r\in R`$ is protected if $`2u-v\equiv r\pmod b`$, with $`u,v\in R`$, forces $`u=v=r`$. This condition includes progressions whose endpoints coincide modulo an even modulus.

**Fiber lemma.** If $`r`$ is protected, put $`T_r=\{t\ge0:bt+r\in S\}`$. Then

```math
H(T_r)=\{t\ge0:bt+r\in H(S)\}.
```

Indeed every ordered cover of a point $`bt+r`$ must use two terms in its own residue class. Removing the common residue and dividing by $`b`$ gives precisely the ordered covers in $`T_r`$. Membership also agrees, so the identity holds even for the initial omitted points. The fiber is progression-free and has finite omitted set, and hence is itself a finite-seed Stanley sequence: it is infinite, and after its last omission membership is prescribed by ordered coverage.

If $`b>h`$, no positive integer is omitted in the fiber. If $`0\in T_r`$, greedy uniqueness gives $`T_r=C`$, the classical ternary sequence. Otherwise $`1\in T_r`$, since an absent one could have no ordered cover without zero. Scanning from one now gives $`T_r=1+C`$. Thus even one protected residue at any such modulus puts a full affine copy of $`C`$ in $`S`$. In particular $`S`$ cannot have Type 2 growth in that case.

**Characterization.** A normalized finite-seed Stanley sequence is modular in the sense of Moy and Rolnick if and only if at some modulus $`b\ge2`$ greater than $`h`$, its entire residue support is three-free modulo $`b`$. Equivalently, every occupied residue is protected. In the forward direction such moduli exist arbitrarily far out. The reverse direction assumes neither equal block patterns nor an a priori representation of $`S`$ as a product.

For the reverse direction, apply the fiber lemma separately to every occupied residue. There are numbers $`e_r\in\{0,1\}`$ such that

```math
S=\bigcup_{r\in R}\bigl(r+b(e_r+C)\bigr).
```

Since $`C=\{0,1\}+3C`$, this becomes $`S=E+3bC`$ with $`E=\{r+b(e_r+i):r\in R,\ i\in\{0,1\}\}\subset[0,3b)`$. The pattern at width $`3b`$ passes the [four-block test](finite-recognition.md), whose proof establishes modular three-freeness and ordered modular coverage for $`E`$. Also $`0\in E`$. Thus $`E`$ is a modular set and generates $`S`$. This proves the reverse implication, and gives its repeat factor bound $`3b`$ for this representation.

Conversely [Moy and Rolnick, Theorem 2.4](https://arxiv.org/abs/1502.06013) give $`S=D+NC`$ for a modular digit set $`D`$ modulo $`N`$. At modulus $`N3^j`$ the support is $`D+N C_j`$, where $`C_j=C\cap[0,3^j)`$. Any modular progression projects to identical low digits in $`D`$, and after division its high parts are a modular progression in $`C_j`$. At each low ternary position, digits zero and one solve $`2u=v+w\pmod3`$ only on the diagonal. Digit induction gives identical high parts. The support is therefore three-free at arbitrarily large moduli. ∎

The hypothesis uses the full infinite residue support; observing only the residues of a prefix does not certify it. A prospective Type 2 or slower-counting counterexample must admit a nontrivial modular cover of **every** occupied residue at **every** modulus greater than its largest omission. Conversely the characterization alone gives no growth bound when all residues admit such covers.
